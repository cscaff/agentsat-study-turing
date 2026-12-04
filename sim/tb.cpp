// Verilator testbench driving the Solver interface directly.
//
// Usage: Vsolver [options] file.cnf[.xz|.gz] ...
//   --max-cycles N    solve cycle cap per instance (default 10000000)
//   --idle-cap N      cap on cycles waiting for idle after abort (default 2000000)
//   --load-gap N      idle cycles inserted between load words (default 0)
//   --repeat N        run the whole list N times (abort in between), compare cycles/results
//   --files-from F    read more instance paths from file F (one per line, "-" = stdin)
//   --trace F.vcd     dump a VCD (only if built with TRACE=1)
//   --no-model        skip reading/verifying the model
//   --show-model      print the model read back (DIMACS "v ..." line)
//   --model-delay N   cycles to wait after done before reading the model (default 8)
//
// The sequence mimics design.py: abort is held high (with sizes zeroed) for at
// least 3 cycles and until idle is seen; then sizes are set, the clause stream is
// sent (only while load_ready), then a 1-cycle start pulse, then we wait for
// done/rejected. On SAT the model is read with model_addr = 0..nvars-1, model_val
// sampled one cycle after the address is set, and every clause is checked.
//
// One line per run:
//   name result=SAT|UNSAT|UNKNOWN|REJECTED|TIMEOUT|... cycles=N model=ok|BAD|- info=N idle=N load=N
// Exit status: 1 if any model is BAD or a protocol error occurred, 2 if a --repeat
// run did not reproduce, else 0.

#include "Vsolver.h"
#include "verilated.h"
#if VM_TRACE
#include "verilated_vcd_c.h"
#endif
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <vector>

struct Cnf {
    std::string path, name;
    long nvars = 0, nclauses_hdr = 0;
    std::vector<int> stream;  // literals and 0 terminators
    std::vector<std::vector<int>> clauses;
    long nlits = 0;
};

static bool read_cnf(const std::string &path, Cnf &c) {
    c.path = path;
    size_t s = path.find_last_of('/');
    c.name = s == std::string::npos ? path : path.substr(s + 1);
    std::string cmd;
    auto ends = [&](const char *suf) {
        size_t n = strlen(suf);
        return path.size() >= n && path.compare(path.size() - n, n, suf) == 0;
    };
    FILE *f;
    bool piped = false;
    if (ends(".xz") || ends(".gz") || ends(".bz2")) {
        const char *tool = ends(".xz") ? "xz -dc" : ends(".gz") ? "gzip -dc" : "bzip2 -dc";
        cmd = std::string(tool) + " '" + path + "'";
        f = popen(cmd.c_str(), "r");
        piped = true;
    } else {
        f = fopen(path.c_str(), "r");
    }
    if (!f) return false;
    std::string data;
    char buf[1 << 16];
    size_t n;
    while ((n = fread(buf, 1, sizeof buf, f)) > 0) data.append(buf, n);
    if (piped ? pclose(f) != 0 : fclose(f) != 0) return false;

    std::vector<int> cur;
    const char *p = data.c_str(), *end = p + data.size();
    bool hdr = false;
    while (p < end) {
        while (p < end && (*p == ' ' || *p == '\t' || *p == '\r' || *p == '\n')) p++;
        if (p >= end) break;
        if (*p == 'c') { while (p < end && *p != '\n') p++; continue; }
        if (*p == '%') break;  // SATLIB end marker
        if (*p == 'p') {
            long v = 0, cl = 0;
            if (sscanf(p, "p cnf %ld %ld", &v, &cl) != 2) return false;
            c.nvars = v; c.nclauses_hdr = cl; hdr = true;
            while (p < end && *p != '\n') p++;
            continue;
        }
        char *e;
        long x = strtol(p, &e, 10);
        if (e == p) { fprintf(stderr, "%s: parse error\n", path.c_str()); return false; }
        p = e;
        c.stream.push_back((int)x);
        if (x == 0) { c.clauses.push_back(cur); cur.clear(); }
        else { cur.push_back((int)x); c.nlits++; if (labs(x) > c.nvars && hdr) {} }
    }
    if (!cur.empty()) { c.clauses.push_back(cur); c.stream.push_back(0); }
    if (!hdr) { fprintf(stderr, "%s: no header\n", path.c_str()); return false; }
    if ((long)c.clauses.size() != c.nclauses_hdr)
        fprintf(stderr, "%s: warning: header says %ld clauses, found %zu\n", path.c_str(),
                c.nclauses_hdr, c.clauses.size());
    return true;
}

static Vsolver *top;
#ifdef PROF
static uint64_t prof[256];
static void prof_dump() {
    fprintf(stderr, "PROF");
    for (int i = 0; i < 256; i++) if (prof[i]) fprintf(stderr, " %d:%llu", i, (unsigned long long)prof[i]);
    fprintf(stderr, "\n");
}
#endif
static uint64_t total_cycles = 0;
#if VM_TRACE
static VerilatedVcdC *tfp = nullptr;
static uint64_t simtime = 0;
#endif

static inline void tick() {
    top->clk = 0;
    top->eval();
#if VM_TRACE
    if (tfp) tfp->dump(simtime++);
#endif
    top->clk = 1;
    top->eval();
#if VM_TRACE
    if (tfp) tfp->dump(simtime++);
#endif
    total_cycles++;
}

static void clear_inputs() {
    top->start = 0;
    top->load_valid = 0;
    top->load_data = 0;
}

struct Res {
    std::string result;
    uint64_t cycles = 0, idle = 0, load = 0;
    uint32_t info = 0;
    std::string model = "-";
    bool proto_err = false;
};

static uint64_t max_cycles = 10000000, idle_cap = 2000000, load_gap = 0;
static bool read_model = true, show_model = false;
static uint64_t model_delay = 8;

// Abort as design.py does: abort high (sizes 0) >= 3 cycles and until idle.
static bool do_abort(uint64_t &lat) {
    clear_inputs();
    top->nvars = top->nclauses = top->nlits = 0;
    top->model_addr = 0;
    top->abort_in = 1;
    lat = 0;
    for (;;) {
        tick();
        lat++;
        if (lat >= 3 && top->idle) break;
        if (lat > idle_cap) { top->abort_in = 0; return false; }
    }
    top->abort_in = 0;
    tick();
    return true;
}

static Res run(const Cnf &c) {
    Res r;
    if (!do_abort(r.idle)) { r.result = "IDLE_TIMEOUT"; r.proto_err = true; return r; }
    // sizes written while idle (also resets model_addr to 0 in the shell)
    top->nvars = (uint32_t)c.nvars;
    top->nclauses = (uint32_t)c.clauses.size();
    top->nlits = (uint32_t)c.nlits;
    top->model_addr = 0;
    tick();
    // clause stream
    size_t i = 0;
    uint64_t gap = 0;
    while (i < c.stream.size()) {
        top->load_data = (uint32_t)c.stream[i];
        top->load_valid = 0;
        top->eval();
        if (gap == 0 && top->load_ready) {
            top->load_valid = 1;
            i++;
            gap = load_gap;
        } else if (gap) {
            gap--;
        }
        tick();
        r.load++;
        if (r.load > max_cycles + c.stream.size() * (load_gap + 1)) {
            clear_inputs();
            r.result = "LOAD_STALL";
            return r;
        }
    }
    clear_inputs();
    top->eval();
    // start pulse
    top->start = 1;
    tick();
    top->start = 0;
    r.cycles = 1;
    for (;;) {
        if (top->rejected) { r.result = "REJECTED"; break; }
        if (top->done) {
            switch (top->result) {
                case 0: r.result = "UNKNOWN"; break;
                case 1: r.result = "SAT"; break;
                case 2: r.result = "UNSAT"; break;
                default: r.result = "BADRESULT"; r.proto_err = true;
            }
            r.info = top->info;
            break;
        }
        if (r.cycles >= max_cycles) { r.result = "TIMEOUT"; break; }
#ifdef PROF
        prof[top->dbg_st & 255]++;
#endif
        tick();
        r.cycles++;
    }
    if (r.result == "SAT" && read_model) {
        std::vector<uint8_t> val(c.nvars + 1, 0);
        for (uint64_t k = 0; k < model_delay; k++) tick();  // the real shell reads much later
        for (long v = 0; v < c.nvars; v++) {
            top->model_addr = (uint32_t)v;
            tick();
            val[v + 1] = top->model_val & 1;
        }
        bool ok = true;
        for (auto &cl : c.clauses) {
            bool sat = false;
            for (int l : cl) {
                long v = labs(l);
                if (v <= c.nvars && (val[v] ? l > 0 : l < 0)) { sat = true; break; }
            }
            if (!sat) { ok = false; break; }
        }
        r.model = ok ? "ok" : "BAD";
        if (show_model) {
            printf("v");
            for (long v = 1; v <= c.nvars; v++) printf(" %ld", val[v] ? v : -v);
            printf(" 0\n");
        }
    }
    return r;
}

int main(int argc, char **argv) {
    Verilated::commandArgs(argc, argv);
    std::vector<std::string> files;
    int repeat = 1;
    const char *trace = nullptr;
    for (int i = 1; i < argc; i++) {
        std::string a = argv[i];
        auto need = [&]() -> const char * {
            if (i + 1 >= argc) { fprintf(stderr, "missing value for %s\n", a.c_str()); exit(64); }
            return argv[++i];
        };
        if (a == "--max-cycles") max_cycles = strtoull(need(), 0, 0);
        else if (a == "--idle-cap") idle_cap = strtoull(need(), 0, 0);
        else if (a == "--load-gap") load_gap = strtoull(need(), 0, 0);
        else if (a == "--repeat") repeat = atoi(need());
        else if (a == "--trace") trace = need();
        else if (a == "--no-model") read_model = false;
        else if (a == "--show-model") show_model = true;
        else if (a == "--model-delay") model_delay = strtoull(need(), 0, 0);
        else if (a == "--files-from") {
            std::string fn = need();
            std::istream *in = &std::cin;
            std::ifstream fs;
            if (fn != "-") { fs.open(fn); in = &fs; }
            std::string line;
            while (std::getline(*in, line)) if (!line.empty()) files.push_back(line);
        } else if (a.rfind("+verilator", 0) == 0) {
        } else if (a.rfind("--", 0) == 0) { fprintf(stderr, "unknown option %s\n", a.c_str()); return 64; }
        else files.push_back(a);
    }
    if (files.empty()) { fprintf(stderr, "usage: %s [options] file.cnf[.xz] ...\n", argv[0]); return 64; }

    top = new Vsolver;
#if VM_TRACE
    if (trace) { Verilated::traceEverOn(true); tfp = new VerilatedVcdC; top->trace(tfp, 99); tfp->open(trace); }
#else
    if (trace) fprintf(stderr, "warning: built without TRACE=1, --trace ignored\n");
#endif
    // power-up: idle must be high without any abort
    clear_inputs();
    top->abort_in = 0;
    top->rst = 1;
    tick(); tick();
    top->rst = 0;
    top->eval();
    int rc = 0;
    if (!top->idle) { printf("WARNING: idle low at power-up\n"); rc = 1; }

    auto t0 = std::chrono::steady_clock::now();
    std::map<std::string, std::pair<std::string, uint64_t>> first;
    Cnf c;
    for (int rep = 0; rep < repeat; rep++) {
        for (auto &fn : files) {
            c = Cnf();
            if (!read_cnf(fn, c)) { printf("%s result=READ_ERROR\n", fn.c_str()); rc = rc ? rc : 1; continue; }
            Res r = run(c);
            printf("%s result=%s cycles=%llu model=%s info=%u idle=%llu load=%llu", c.name.c_str(),
                   r.result.c_str(), (unsigned long long)r.cycles, r.model.c_str(), r.info,
                   (unsigned long long)r.idle, (unsigned long long)r.load);
            if (r.idle > 1000) printf(" IDLE_SLOW");
            if (r.model == "BAD" || r.proto_err) rc = 1;
            if (repeat > 1) {
                std::string key = fn;
                if (rep == 0) first[key] = {r.result, r.cycles};
                else {
                    auto &f = first[key];
                    bool same = f.first == r.result && f.second == r.cycles;
                    printf(" repro=%s", same ? "same" : "DIFF");
                    if (!same) { printf("(first %s %llu)", f.first.c_str(), (unsigned long long)f.second); if (!rc) rc = 2; }
                }
            }
            printf("\n");
            fflush(stdout);
        }
    }
    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    fprintf(stderr, "sim: %llu cycles in %.2f s (%.0f cycles/s)\n", (unsigned long long)total_cycles, dt,
            dt > 0 ? total_cycles / dt : 0.0);
#if VM_TRACE
    if (tfp) tfp->close();
#endif
    top->final();
    delete top;
#ifdef PROF
    prof_dump();
#endif
    return rc;
}
