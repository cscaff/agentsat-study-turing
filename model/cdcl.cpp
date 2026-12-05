// Software model of the Team Turing hardware CDCL solver (solver.py, "v1") with a
// cycle cost model, plus switchable heuristics for what-if experiments.
//
// With default flags the model mirrors the v1 FSM data structures exactly
// (arena layout, linked watch lists with push-front, scan order, analysis order,
// VMTF queue + qsearch pointer, Luby, reduce/compaction/relink order), so the
// conflict count and the cycle count should match the Verilator sim.
//
// Build: g++ -O2 -o cdcl cdcl.cpp
// Usage: cdcl [options] file.cnf     (see usage() below)
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <cmath>
#include <string>
#include <vector>
#include <chrono>
#include <algorithm>

using namespace std;
typedef uint32_t u32;

// ------------------------------------------------------------------ options
struct Opt {
  long arena = 65536;          // arena words
  string layout = "v1";      // capacity accounting: v1 | v2 (36-bit words) | v3 (72-bit words) | v6 (36-bit)
  long cap = 0;                // capacity in layout words (v2/v3)
  int maxvars = 4095;
  int maxlen = 8190;           // LENB=13
  // restarts
  string restart = "luby";     // luby | ema | none | switch
  int luby_unit = 128;
  double ema_fast = 1.0 / 32, ema_slow = 1.0 / 4096, ema_margin = 1.25;
  int ema_min = 50;            // min conflicts between EMA restarts
  long switch_first = 1000;    // 'switch': focused(EMA) / stable(Luby) mode lengths (conflicts)
  double switch_mult = 2.0;
  int stable_unit = 1024;      // luby unit in stable mode
  // minimization
  string minimize = "none";    // none | local | recursive
  // reduce
  long reduce_first = 2000, reduce_inc = 300;
  double keep_frac = 0.5;
  int protect_lbd = 0;         // learned clauses with lbd <= this are never deleted
  // decision
  string decide = "vmtf";      // vmtf | vsids
  double vsids_decay = 0.95;
  string bump = "all";        // VMTF bump set/order: all (v1, seen order) | learned | sorted (by old stamp)
  // phases
  string phase = "saved";      // false | saved | target
  long rephase = 0;            // rephase interval (conflicts, arithmetic growth); 0 = off
  // budgets
  double max_cycles = 1e10;
  double wall = 0;             // seconds, 0 = none
  bool verbose = false;
  unsigned seed = 0;           // !=0: shuffle clause order and literal order (variance estimates)
};
Opt O;

// ------------------------------------------------------------------ cycle costs
// Defaults = v1 FSM state counts (see solver.py).
struct Cost {
  double prop_entry = 4;   // P_NEXT P_HEAD P_HEAD2 + final W_START
  double visit = 4;        // W_START W1 W2 W3
  double scan_fix = 2, scan_lit = 1, scan_nf = 1;  // pipelined scan (+1 drain if no replacement)
  double move = 4;         // W_FOUND..W_F4
  double norep = 1;        // W_NOREP (unit / conflict)
  double an_init = 1, an_clause = 3, an_lit = 2, an_lit_new = 1, an_lit_lower = 1;
  double an_trail = 3, an_resolve = 1, an_fin = 4, an_fin_lit = 1;
  double min_clause = 2, min_lit = 3, lbd_lit = 2;
  double bump_var = 5, bump_last = 2, bump_fix = 1;
  // VSIDS: binary heap in BRAM; each sift op costs (levels moved + 1) * per-level cost
  double sort_lvl = 0;     // sorted VMTF bump: cycles per var per log2(n) merge level
  double vsids_bump = 3, heap_up = 3, heap_down = 5;
  double visit_true = -1;   // watch visit when the other watch is true (-1: = visit)
  double bt_fix = 1, bt_loop_fix = 4, bt_var = 1;
  double learn = 1, link = 5, post = 1, rs = 1;
  double dec_step = 2, dec_fix = 1;
  double target_var = 1, rephase_var = 1;
  double red_fix = 20, red_hist = 2, red_head = 1, red_walk = 2, red_copy_fix = 2,
         red_copy_lit = 1, red_link = 5;
  double init_var = 1, unit = 3, final_var = 2, final_clause = 3, final_lit = 3;
};
Cost K;

enum Cat { C_BCP, C_ANA, C_MIN, C_BUMP, C_BT, C_DEC, C_LEARN, C_RED, C_OTHER, NCAT };
const char *catname[NCAT] = {"bcp", "ana", "min", "bump", "bt", "dec", "learn", "red", "other"};
double cyc[NCAT];
inline double total_cycles() { double s = 0; for (int i = 0; i < NCAT; i++) s += cyc[i]; return s; }

// ------------------------------------------------------------------ instance
int nvars = 0;
vector<vector<int>> cnf;   // original clauses (DIMACS ints) for model checking

static bool parse(const char *fn) {
  FILE *f = fopen(fn, "r");
  if (!f) { perror(fn); return false; }
  int c, nv = 0, nc = 0;
  vector<int> cur;
  while ((c = fgetc(f)) != EOF) {
    if (c == 'c' || c == 'p' || c == '%') {
      if (c == 'p') { if (fscanf(f, " cnf %d %d", &nv, &nc) != 2) {} }
      while (c != '\n' && c != EOF) c = fgetc(f);
      continue;
    }
    if (isspace(c)) continue;
    ungetc(c, f);
    int x;
    if (fscanf(f, "%d", &x) != 1) break;
    if (x == 0) { cnf.push_back(cur); cur.clear(); }
    else { cur.push_back(x); if (abs(x) > nv) nv = abs(x); }
  }
  if (!cur.empty()) cnf.push_back(cur);
  fclose(f);
  nvars = nv;
  return true;
}

// ------------------------------------------------------------------ solver state
// literal = 2*var + neg
vector<u32> A;             // arena
vector<u32> head;          // watch list heads per literal: c<<1|slot
vector<uint8_t> asg, valv, phase, tphase, bphase, seen;
vector<int> level;
vector<u32> reason;
vector<int> trail, tlim;   // tlim[l] = trail position of the decision of level l
int trail_len = 0, qhead = 0, dl = 0;
u32 freep, orig_end;
long nlearned = 0;
// VMTF
vector<int> qprev, qnext;
vector<long> stampv;
int qlast, qsearch; long search_stamp, stamp_ctr;
// VSIDS
vector<double> act; double var_inc = 1;
vector<int> heap, hpos;
// LBD
vector<long> lvlmark; long lbd_stamp = 0;
// counters
long n_confl = 0, n_dec = 0, n_prop = 0, n_restart = 0, n_reduce = 0, n_learnlits = 0, n_minlits = 0;
long rs_cnt = 0, lu_u = 1, lu_v = 1, rd_cnt = 0, rd_lim;
// EMA
double ema_f = 0, ema_s = 0, ema_fb = 1, ema_sb = 1;
bool stable_mode = false; long mode_next = 0, mode_len = 0, n_switch = 0;
// target / best phases
long target_size = 0, best_size = 0, next_rephase = 0, n_rephase = 0;

const u32 LBDSH = 13, LRN = 1u << 17;
inline u32 hlen(u32 h) { return h & 0x1fff; }
inline u32 hlbd(u32 h) { return (h >> 13) & 15; }
inline int var(int l) { return l >> 1; }
inline bool ltrue(int l) { int v = l >> 1; return asg[v] && valv[v] == !(l & 1); }
inline bool lfalse(int l) { int v = l >> 1; return asg[v] && valv[v] == (l & 1); }
// Capacity accounting. layout v1 (default): the 18-bit arena itself (3+len words per clause).
// layout v2/v3: capacity --cap in that layout's words; the internal arena is just made large.
long used_units = 0;
inline long csize(long len, bool learned) {
  if (O.layout == "v2") return 2 + (len - 1) / 2;
  if (O.layout == "v6") return (!learned && len == 3) ? 2 : 2 + len / 3;
  if (O.layout == "v3") return (!learned && len == 3) ? 1 : 1 + (len + 2) / 5;
  return 3 + len;
}
inline bool fits(long extra) {   // room for `extra` more units plus a max-size learned clause
  if (O.layout == "v1") return (long)freep + extra + nvars + 8 < O.arena;
  return used_units + extra + csize(nvars, true) < O.cap;
}
inline bool room_ok() { return fits(0); }

inline void enqueue(int l, int lvl, u32 r) {
  int v = l >> 1;
  asg[v] = 1; valv[v] = !(l & 1); level[v] = lvl; reason[v] = r;
  trail[trail_len++] = l;
}

// ---- VSIDS heap
inline bool hless(int a, int b) { return act[a] > act[b]; }
void heap_up(int i) {
  int v = heap[i];
  while (i > 0) {
    int p = (i - 1) >> 1;
    if (!hless(v, heap[p])) break;
    heap[i] = heap[p]; hpos[heap[i]] = i; i = p; cyc[C_BUMP] += K.heap_up;
  }
  cyc[C_BUMP] += K.heap_up;
  heap[i] = v; hpos[v] = i;
}
void heap_down(int i) {
  int v = heap[i], n = heap.size();
  for (;;) {
    int c = 2 * i + 1;
    if (c >= n) break;
    if (c + 1 < n && hless(heap[c + 1], heap[c])) c++;
    if (!hless(heap[c], v)) break;
    heap[i] = heap[c]; hpos[heap[i]] = i; i = c; cyc[C_DEC] += K.heap_down;
  }
  cyc[C_DEC] += K.heap_down;
  heap[i] = v; hpos[v] = i;
}
void heap_insert(int v) {
  if (hpos[v] >= 0) return;
  heap.push_back(v); hpos[v] = heap.size() - 1; heap_up(heap.size() - 1);
  cyc[C_BT] += 1;
}
int heap_pop() {
  int v = heap[0]; int last = heap.back(); heap.pop_back(); hpos[v] = -1;
  if (!heap.empty()) { heap[0] = last; hpos[last] = 0; heap_down(0); }
  return v;
}

// ---- link clause at c (watches lits at c+3 and c+4), push-front
inline void link(u32 c) {
  int l0 = A[c + 3], l1 = A[c + 4];
  A[c + 1] = head[l0]; head[l0] = (c << 1);
  A[c + 2] = head[l1]; head[l1] = (c << 1) | 1;
}

// ---- backtrack to level b (mirrors BT0/BT1/BT_LOOP)
void backtrack(int b) {
  cyc[C_BT] += K.bt_fix;
  if (dl == b) return;
  int tpos = tlim[b + 1];
  cyc[C_BT] += K.bt_loop_fix + K.bt_var * (trail_len - tpos);
  for (int i = trail_len - 1; i >= tpos; i--) {
    int l = trail[i], v = l >> 1;
    asg[v] = 0;
    if (O.phase != "false") phase[v] = !(l & 1);
    if (O.decide == "vmtf") {
      if (stampv[v] > search_stamp) { qsearch = v; search_stamp = stampv[v]; }
    } else heap_insert(v);
  }
  trail_len = tpos; qhead = tpos; dl = b;
}

// ---- propagate; returns conflict clause address or 0
u32 propagate() {
  while (qhead < trail_len) {
    int fl = trail[qhead++] ^ 1;
    n_prop++;
    cyc[C_BCP] += K.prop_entry;
    long prev = -1;  // -1: head[fl], else arena address
    u32 cur = head[fl];
    while (cur) {
      u32 cc = cur >> 1, cs = cur & 1;
      u32 nxt = A[cc + 1 + cs];
      int other = A[cc + 4 - cs];
      bool ot = ltrue(other);
      cyc[C_BCP] += (ot && K.visit_true >= 0) ? K.visit_true : K.visit;
      if (ot) { prev = cc + 1 + cs; cur = nxt; continue; }
      u32 len = hlen(A[cc]);
      bool found = false;
      if (len > 2) {
        u32 k;
        for (k = 2; k < len; k++) if (!lfalse(A[cc + 3 + k])) { found = true; break; }
        cyc[C_BCP] += K.scan_fix + K.scan_lit * (found ? k - 1 : len - 2) + (found ? 0 : K.scan_nf);
        if (found) {
          int fq = A[cc + 3 + k];
          A[cc + 3 + cs] = fq; A[cc + 3 + k] = fl;
          A[cc + 1 + cs] = head[fq]; head[fq] = cur;
          if (prev < 0) head[fl] = nxt; else A[prev] = nxt;
          cyc[C_BCP] += K.move;
          cur = nxt; continue;
        }
      }
      cyc[C_BCP] += K.norep;
      if (!asg[other >> 1]) {
        enqueue(other, dl, cc);
        prev = cc + 1 + cs; cur = nxt; continue;
      }
      return cc;  // conflict
    }
  }
  return 0;
}

// ---- analysis (mirrors A_* states), result: learned lits in lits[], btl, lbd
vector<int> lits, bumpbuf, toclear, stk, removed;
int btl, lbd;

static inline u32 abstract_level(int v) { return 1u << (level[v] & 31); }

bool lit_redundant(int p, u32 abs_levels) {
  // MiniSat recursive minimization (seen used as "in clause or proven redundant")
  stk.clear(); stk.push_back(p);
  size_t top = toclear.size();
  while (!stk.empty()) {
    int q = stk.back(); stk.pop_back();
    u32 r = reason[q >> 1];
    u32 len = hlen(A[r]);
    cyc[C_MIN] += K.min_clause;
    for (u32 i = 0; i < len; i++) {
      int l = A[r + 3 + i], v = l >> 1;
      if (v == (q >> 1)) continue;
      cyc[C_MIN] += K.min_lit;
      if (!seen[v] && level[v] > 0) {
        if (reason[v] != 0 && (abstract_level(v) & abs_levels) != 0) {
          seen[v] = 1; stk.push_back(l); toclear.push_back(v);
        } else {
          for (size_t j = top; j < toclear.size(); j++) seen[toclear[j]] = 0;
          toclear.resize(top);
          return false;
        }
      }
    }
  }
  return true;
}

void analyze(u32 confl) {
  cyc[C_ANA] += K.an_init;
  lbd_stamp++; lvlmark[dl] = lbd_stamp; lbd = 1;
  int counter = 0, pvar = 0, ti = trail_len - 1;
  btl = 0; int bt_pos = 0, bt_lit = 0;
  lits.assign(1, 0); bumpbuf.clear();
  u32 cl = confl;
  int uip;
  for (;;) {
    u32 len = hlen(A[cl]);
    cyc[C_ANA] += K.an_clause;
    for (u32 k = 0; k < len; k++) {
      int q = A[cl + 3 + k], v = q >> 1;
      cyc[C_ANA] += K.an_lit;
      if (v == pvar) continue;
      cyc[C_ANA] += K.an_lit_new;
      if (!seen[v] && level[v] != 0) {
        seen[v] = 1; bumpbuf.push_back(v);
        if (level[v] == dl) counter++;
        else {
          cyc[C_ANA] += K.an_lit_lower;
          if (level[v] > btl) { btl = level[v]; bt_pos = lits.size(); bt_lit = q; }
          lits.push_back(q);
          if (lvlmark[level[v]] != lbd_stamp) { lvlmark[level[v]] = lbd_stamp; lbd++; }
        }
      }
    }
    // walk trail
    for (;;) {
      cyc[C_ANA] += K.an_trail;
      int tv = trail[ti--];
      if (seen[tv >> 1]) {
        seen[tv >> 1] = 0;
        if (counter == 1) { uip = tv ^ 1; goto done; }
        counter--;
        cyc[C_ANA] += K.an_resolve;
        pvar = tv >> 1; cl = reason[pvar];
        break;
      }
    }
  }
done:
  lits[0] = uip;
  // minimization (on lits[1..], seen still set for them)
  if (O.minimize != "none" && lits.size() > 2) {
    toclear.clear();
    u32 abs_levels = 0;
    for (size_t i = 1; i < lits.size(); i++) abs_levels |= abstract_level(lits[i] >> 1);
    size_t j = 1;
    removed.clear();
    for (size_t i = 1; i < lits.size(); i++) {
      int l = lits[i], v = l >> 1;
      bool keep;
      cyc[C_MIN] += K.min_lit;
      if (reason[v] == 0) keep = true;
      else if (O.minimize == "local") {
        keep = false;
        u32 r = reason[v], len = hlen(A[r]);
        cyc[C_MIN] += K.min_clause;
        for (u32 k = 0; k < len; k++) {
          int q = A[r + 3 + k], w = q >> 1;
          if (w == v) continue;
          cyc[C_MIN] += K.min_lit;
          if (!seen[w] && level[w] > 0) { keep = true; break; }
        }
      } else keep = !lit_redundant(l, abs_levels);
      if (keep) lits[j++] = l; else removed.push_back(l);
    }
    n_minlits += lits.size() - j;
    // clear: removed lits keep seen until the end (needed by later checks), cleared below
    lits.resize(j);
    for (int l : removed) seen[l >> 1] = 0;
    for (int v : toclear) seen[v] = 0;
    // recompute LBD, btl, bt_pos
    lbd_stamp++; lvlmark[dl] = lbd_stamp; lbd = 1; btl = 0; bt_pos = 0;
    for (size_t i = 1; i < lits.size(); i++) {
      int v = lits[i] >> 1;
      cyc[C_MIN] += K.lbd_lit;
      if (level[v] > btl) { btl = level[v]; bt_pos = i; bt_lit = lits[i]; }
      if (lvlmark[level[v]] != lbd_stamp) { lvlmark[level[v]] = lbd_stamp; lbd++; }
    }
  }
  // A_CLR / A_SW
  cyc[C_ANA] += K.an_fin + K.an_fin_lit * (lits.size() - 1);
  for (size_t i = 1; i < lits.size(); i++) seen[lits[i] >> 1] = 0;
  if (lits.size() >= 2) { swap(lits[1], lits[bt_pos]); (void)bt_lit; }
  n_learnlits += lits.size();
}

void bump() {
  cyc[C_BUMP] += K.bump_fix;
  if (O.decide == "vmtf") {
    if (O.bump == "learned") { bumpbuf.clear(); for (int l : lits) bumpbuf.push_back(l >> 1); }
    else if (O.bump == "sorted") cyc[C_BUMP] += K.sort_lvl * bumpbuf.size() * ceil(log2(bumpbuf.size() + 1.0)),
      sort(bumpbuf.begin(), bumpbuf.end(), [](int a, int b) { return stampv[a] < stampv[b]; });
    for (int v : bumpbuf) {
      if (v == qlast) { stampv[v] = ++stamp_ctr; cyc[C_BUMP] += K.bump_last; continue; }
      cyc[C_BUMP] += K.bump_var;
      int p = qprev[v], n = qnext[v];
      if (p) qnext[p] = n;
      qprev[n] = p;
      qnext[qlast] = v; qprev[v] = qlast; stampv[v] = ++stamp_ctr; qlast = v; qnext[v] = 0;
    }
  } else {
    for (int v : bumpbuf) {
      cyc[C_BUMP] += K.vsids_bump;
      act[v] += var_inc;   // 32-bit fixed point (integer-valued)
      if (hpos[v] >= 0) heap_up(hpos[v]);
    }
    var_inc = floor(var_inc / O.vsids_decay);
    if (var_inc > (double)(1 << 28)) {  // rescale pass >> 20
      for (int i = 1; i <= nvars; i++) act[i] = floor(act[i] / (1 << 20));
      var_inc = floor(var_inc / (1 << 20));
      cyc[C_BUMP] += nvars;
    }
  }
}

// decision: returns false if all assigned
bool decide() {
  cyc[C_DEC] += K.dec_fix;
  int v;
  if (O.decide == "vmtf") {
    for (;;) {
      cyc[C_DEC] += K.dec_step;
      if (qsearch == 0) return false;
      if (asg[qsearch]) { qsearch = qprev[qsearch]; continue; }
      break;
    }
    v = qsearch; search_stamp = stampv[v];
  } else {
    for (;;) {
      cyc[C_DEC] += K.dec_step;
      if (heap.empty()) return false;
      v = heap_pop();
      if (!asg[v]) break;
    }
  }
  int ph;
  if (O.phase == "target" && stable_mode && tphase[v] < 2) ph = tphase[v];
  else ph = phase[v];
  tlim[dl + 1] = trail_len;
  dl++; n_dec++;
  enqueue(2 * v + (ph ? 0 : 1), dl, 0);
  return true;
}

// ---- reduce (mirrors R_* states); returns false on give-up
bool reduce() {
  for (;;) {
    n_reduce++;
    cyc[C_RED] += K.red_fix;
    long hist[16] = {0};
    for (u32 a = orig_end; a < freep; a += 3 + hlen(A[a])) {
      cyc[C_RED] += K.red_hist;
      if (O.protect_lbd && (long)hlbd(A[a]) <= O.protect_lbd) continue;
      hist[hlbd(A[a])]++;
    }
    long nprot = 0;
    if (O.protect_lbd) { long s = 0; for (int i = 0; i < 16; i++) s += hist[i]; nprot = nlearned - s; }
    long cand = nlearned - nprot;
    long keep = (O.keep_frac == 0.5) ? (cand >> 1) : (long)(cand * O.keep_frac);
    long cum = 0, quota = 0; int thr = 15; bool tf = false;
    for (int j = 0; j < 16; j++) {
      long nc = cum + hist[j]; cum = nc;
      if (!tf && nc >= keep) { thr = j; quota = nc - keep; tf = true; }
    }
    cyc[C_RED] += K.red_head * (2 * nvars + 2);
    fill(head.begin(), head.end(), 0);
    u32 src = 4, dst = 4; long nunits_kept = 0, eqdel = 0, kept = 0, ndel = 0;
    while (src < freep) {
      cyc[C_RED] += K.red_walk;
      u32 h = A[src], hl = hlen(h), hb = hlbd(h);
      bool lrn = h & LRN;
      bool prot = O.protect_lbd && (long)hb <= O.protect_lbd;
      bool iseq = lrn && !prot && hb == (u32)thr;
      bool dele = lrn && !prot && ((int)hb > thr || (iseq && eqdel < quota));
      if (iseq && eqdel < quota) eqdel++;
      if (dele) { ndel++; src += 3 + hl; continue; }
      if (lrn) kept++;
      nunits_kept += csize(hl, lrn);
      u32 cpn = (src == dst) ? 2 : hl;
      cyc[C_RED] += K.red_copy_fix + K.red_copy_lit * cpn + K.red_link;
      if (src != dst) { for (u32 j = 0; j < hl; j++) A[dst + 3 + j] = A[src + 3 + j]; A[dst] = h; }
      link(dst);
      src += 3 + hl; dst += 3 + hl;
    }
    freep = dst; nlearned = kept; rd_cnt = 0; rd_lim += O.reduce_inc; used_units = nunits_kept;
    if (!room_ok()) {
      if (kept == 0 || ndel == 0) return false;
      continue;
    }
    return true;
  }
}

// ---- target / best phase bookkeeping (on conflict, before backtrack)
void update_target() {
  if (O.phase != "target") return;
  long consistent = tlim[dl];  // assignments below the conflict level are conflict-free
  if (stable_mode && consistent > target_size) {
    target_size = consistent;
    cyc[C_LEARN] += K.target_var * consistent;
    for (long i = 0; i < consistent; i++) { int l = trail[i]; tphase[l >> 1] = !(l & 1); }
  }
  if (consistent > best_size) {
    best_size = consistent;
    cyc[C_LEARN] += K.target_var * consistent;
    for (long i = 0; i < consistent; i++) { int l = trail[i]; bphase[l >> 1] = !(l & 1); }
  }
}
void rephase() {
  // cycle: best, original(false), best, inverted(true)
  static const char seq[] = "BOBI";
  char k = seq[n_rephase % 4];
  n_rephase++;
  cyc[C_LEARN] += K.rephase_var * nvars;
  for (int v = 1; v <= nvars; v++) {
    uint8_t p = k == 'B' ? bphase[v] : k == 'O' ? 0 : 1;
    phase[v] = p; tphase[v] = 2;
  }
  target_size = 0; best_size = 0;
}

// ------------------------------------------------------------------ main solve
// returns 10 SAT, 20 UNSAT, 0 unknown (budget), 1 rejected, 2 give up (no room)
int solve(double t0) {
  // ---- load (into arena), mirrors IDLE/LD_* (no dedup, no tautology removal)
  if (nvars > O.maxvars) return 1;
  int nlit = 2 * nvars + 2;
  if (O.layout != "v1") O.arena = 1 << 22;
  A.assign(O.arena + 16, 0);
  used_units = 0;
  head.assign(nlit, 0);
  asg.assign(nvars + 1, 0); valv = asg; phase = asg; tphase.assign(nvars + 1, 2); bphase = asg; seen = asg;
  level.assign(nvars + 1, 0); reason.assign(nvars + 1, 0);
  trail.assign(nvars + 2, 0); tlim.assign(nvars + 2, 0);
  lvlmark.assign(nvars + 2, 0);
  vector<int> units;
  u32 c = 4;
  bool empty = false;
  for (auto &cl : cnf) {
    if (cl.empty()) { empty = true; continue; }
    if ((long)cl.size() > O.maxlen) return 1;
    if (cl.size() >= 2 && (O.layout == "v1" ? (long)c + 3 + (long)cl.size() >= O.arena : used_units + csize(cl.size(), false) > O.cap)) return 1;
    if (cl.size() == 1) { int x = cl[0]; units.push_back(2 * abs(x) + (x < 0)); continue; }
    for (size_t i = 0; i < cl.size(); i++) { int x = cl[i]; A[c + 3 + i] = 2 * abs(x) + (x < 0); }
    A[c] = cl.size();
    used_units += csize(cl.size(), false);
    link(c);
    c += 3 + cl.size();
  }
  if ((long)units.size() >= 4095) return 1;
  if (empty) return 20;
  if (O.layout == "v6" && used_units + 8 > O.cap) return 1;  // originals + 8 words must fit
  freep = orig_end = c;
  // ---- INITQ
  cyc[C_OTHER] += K.init_var * (nvars + 1);
  qprev.assign(nvars + 1, 0); qnext.assign(nvars + 1, 0); stampv.assign(nvars + 1, 0);
  for (int i = 1; i <= nvars; i++) { qprev[i] = i - 1; qnext[i] = (i == nvars) ? 0 : i + 1; stampv[i] = i; }
  qlast = nvars; qsearch = nvars; search_stamp = nvars; stamp_ctr = nvars;
  act.assign(nvars + 1, 0); var_inc = 256; hpos.assign(nvars + 1, -1); heap.clear();
  if (O.decide == "vsids") for (int i = nvars; i >= 1; i--) { heap.push_back(i); hpos[i] = heap.size() - 1; }
  rd_lim = O.reduce_first;
  long ema_since = 0;
  if (O.restart == "switch") { stable_mode = false; mode_len = O.switch_first; mode_next = mode_len; }
  else stable_mode = true;  // target phases are used whenever phase=target outside 'switch'
  if (O.rephase) next_rephase = O.rephase;
  // ---- units
  for (int u : units) {
    cyc[C_OTHER] += K.unit;
    if (lfalse(u)) return 20;
    if (!asg[u >> 1]) enqueue(u, 0, 0);
  }
  auto t_start = chrono::steady_clock::now();
  long iter = 0;
  for (;;) {
    u32 confl = propagate();
    if (confl) {
      if (dl == 0) return 20;
      if (!room_ok()) return 2;
      update_target();
      analyze(confl);
      bump();
      backtrack(btl);
      cyc[C_LEARN] += K.learn;
      if (lits.size() == 1) enqueue(lits[0], 0, 0);
      else {
        u32 cc = freep;
        int lb = lbd > 15 ? 15 : lbd;
        A[cc] = lits.size() | (lb << LBDSH) | LRN;
        for (size_t i = 0; i < lits.size(); i++) A[cc + 3 + i] = lits[i];
        link(cc);
        cyc[C_LEARN] += K.link;
        enqueue(lits[0], dl, cc);
        freep += 3 + lits.size(); nlearned++; used_units += csize(lits.size(), true);
      }
      // POST
      cyc[C_LEARN] += K.post;
      bool mr = (rd_cnt >= rd_lim) || !room_ok();
      n_confl++; rs_cnt++; rd_cnt++;
      // EMA update
      ema_f += O.ema_fast * (lbd - ema_f); ema_fb *= (1 - O.ema_fast);
      ema_s += O.ema_slow * (lbd - ema_s); ema_sb *= (1 - O.ema_slow);
      ema_since++;
      bool do_rs = false;
      bool use_ema = O.restart == "ema" || (O.restart == "switch" && !stable_mode);
      if (O.restart == "switch" && n_confl >= mode_next) {
        stable_mode = !stable_mode; n_switch++;
        mode_len = (long)(mode_len * O.switch_mult); mode_next = n_confl + mode_len;
        rs_cnt = 0; lu_u = 1; lu_v = 1; ema_since = 0; do_rs = true;
        use_ema = !stable_mode;
      }
      if (use_ema) {
        double f = ema_f / (1 - ema_fb), s = ema_s / (1 - ema_sb);
        if (ema_since >= O.ema_min && f > O.ema_margin * s) do_rs = true;
      } else if (O.restart == "luby" || O.restart == "switch") {
        long unit = (O.restart == "switch") ? O.stable_unit : O.luby_unit;
        if (rs_cnt >= lu_v * unit) do_rs = true;
      }
      if (O.rephase && n_confl >= next_rephase) {
        rephase();
        next_rephase = n_confl + O.rephase * (n_rephase + 1);
      }
      if (mr || do_rs) {
        backtrack(0);
        cyc[C_LEARN] += K.rs;
        n_restart++; rs_cnt = 0; ema_since = 0;
        if ((lu_u & -lu_u) == lu_v) { lu_u++; lu_v = 1; } else lu_v <<= 1;
        bool mr2 = (rd_cnt >= rd_lim) || !room_ok();
        if (mr2) if (!reduce()) return 2;
      }
    } else {
      if (!decide()) {
        // SAT: final self-check cost (DBG0/1 + FC*)
        cyc[C_OTHER] += K.final_var * nvars;
        for (auto &cl : cnf) if (cl.size() >= 2) cyc[C_OTHER] += K.final_clause + K.final_lit * cl.size();
        return 10;
      }
    }
    if (total_cycles() > O.max_cycles) return 0;
    if (O.wall > 0 && (++iter & 1023) == 0) {
      double el = chrono::duration<double>(chrono::steady_clock::now() - t_start).count();
      if (el > O.wall) return 3;
    }
  }
}

static void usage() {
  fprintf(stderr,
    "usage: cdcl [opts] file.cnf\n"
    " --max-cycles N  --wall SEC  --arena WORDS  --layout v1|v2|v3 --cap N  --maxvars N\n"
    " --restart luby|ema|none|switch  --luby-unit N  --ema-fast A --ema-slow A --ema-margin M --ema-min N\n"
    "   --switch-first N --switch-mult X --stable-unit N\n"
    " --minimize none|local|recursive\n"
    " --reduce-first N --reduce-inc N --keep-frac F --protect-lbd K\n"
    " --decide vmtf|vsids --vsids-decay D  --bump all|learned|sorted  --v2 (v2 cost profile)\n"
    " --phase false|saved|target --rephase N\n"
    " --cost k=v,k=v...   --fast-bcp  (preset: visit=2 scan_lit=0.5 bump_var=3 prop_entry=2 move=2)\n"
    " --seed N (shuffle clauses/literals)  -v\n");
  exit(1);
}

static void set_cost(const string &kv) {
  size_t eq = kv.find('=');
  if (eq == string::npos) usage();
  string k = kv.substr(0, eq); double v = atof(kv.c_str() + eq + 1);
#define C(x) if (k == #x) { K.x = v; return; }
  C(prop_entry) C(visit) C(scan_fix) C(scan_lit) C(scan_nf) C(move) C(norep) C(an_init) C(an_clause)
  C(an_lit) C(an_lit_new) C(an_lit_lower) C(an_trail) C(an_resolve) C(an_fin) C(an_fin_lit)
  C(min_clause) C(min_lit) C(lbd_lit) C(bump_var) C(bump_last) C(bump_fix) C(sort_lvl) C(vsids_bump) C(heap_up) C(heap_down) C(visit_true)
  C(bt_fix) C(bt_loop_fix) C(bt_var) C(learn) C(link) C(post) C(rs) C(dec_step) C(dec_fix)
  C(target_var) C(rephase_var) C(red_fix) C(red_hist) C(red_head) C(red_walk) C(red_copy_fix)
  C(red_copy_lit) C(red_link) C(init_var) C(unit) C(final_var) C(final_clause) C(final_lit)
#undef C
  fprintf(stderr, "unknown cost key %s\n", k.c_str()); exit(1);
}

int main(int argc, char **argv) {
  const char *fn = nullptr;
  for (int i = 1; i < argc; i++) {
    string a = argv[i];
    auto nx = [&]() -> string { if (i + 1 >= argc) usage(); return argv[++i]; };
    if (a == "--max-cycles") O.max_cycles = atof(nx().c_str());
    else if (a == "--wall") O.wall = atof(nx().c_str());
    else if (a == "--layout") O.layout = nx();
    else if (a == "--cap") O.cap = atol(nx().c_str());
    else if (a == "--arena") O.arena = atol(nx().c_str());
    else if (a == "--maxvars") O.maxvars = atoi(nx().c_str());
    else if (a == "--restart") O.restart = nx();
    else if (a == "--luby-unit") O.luby_unit = atoi(nx().c_str());
    else if (a == "--ema-fast") O.ema_fast = atof(nx().c_str());
    else if (a == "--ema-slow") O.ema_slow = atof(nx().c_str());
    else if (a == "--ema-margin") O.ema_margin = atof(nx().c_str());
    else if (a == "--ema-min") O.ema_min = atoi(nx().c_str());
    else if (a == "--switch-first") O.switch_first = atol(nx().c_str());
    else if (a == "--switch-mult") O.switch_mult = atof(nx().c_str());
    else if (a == "--stable-unit") O.stable_unit = atoi(nx().c_str());
    else if (a == "--minimize") O.minimize = nx();
    else if (a == "--reduce-first") O.reduce_first = atol(nx().c_str());
    else if (a == "--reduce-inc") O.reduce_inc = atol(nx().c_str());
    else if (a == "--keep-frac") O.keep_frac = atof(nx().c_str());
    else if (a == "--protect-lbd") O.protect_lbd = atoi(nx().c_str());
    else if (a == "--decide") O.decide = nx();
    else if (a == "--vsids-decay") O.vsids_decay = atof(nx().c_str());
    else if (a == "--phase") O.phase = nx();
    else if (a == "--rephase") O.rephase = atol(nx().c_str());
    else if (a == "--cost") { string s = nx(); size_t p = 0; while (p <= s.size()) { size_t q = s.find(',', p); if (q == string::npos) q = s.size(); if (q > p) set_cost(s.substr(p, q - p)); p = q + 1; } }
    else if (a == "--bump") O.bump = nx();
    else if (a == "--v2") {  // v2 hardware cost profile
      K.visit = 4; K.visit_true = 2; K.scan_fix = 3; K.scan_lit = 0.5; K.scan_nf = 0; K.move = 4; K.norep = 1;
      K.prop_entry = 4; K.an_lit = 1.2; K.an_lit_new = 0; K.an_lit_lower = 0; K.an_trail = 1;
      K.an_clause = 10; K.an_resolve = 0; K.bump_var = 4;
    }
    else if (a == "--fast-bcp") { K.visit = 2; K.scan_lit = 0.5; K.bump_var = 3; K.prop_entry = 2; K.move = 2; }
    else if (a == "--seed") O.seed = atoi(nx().c_str());
    else if (a == "-v") O.verbose = true;
    else if (a[0] == '-') usage();
    else fn = argv[i];
  }
  if (!fn) usage();
  if (!parse(fn)) return 1;
  if (O.seed) {  // the model is checked against cnf afterwards, order does not matter
    uint64_t x = O.seed * 0x9E3779B97F4A7C15ull + 1;
    auto rnd = [&](size_t n) { x ^= x << 13; x ^= x >> 7; x ^= x << 17; return (size_t)(x % n); };
    for (size_t i = cnf.size(); i > 1; i--) swap(cnf[i - 1], cnf[rnd(i)]);
    for (auto &cl : cnf) for (size_t i = cl.size(); i > 1; i--) swap(cl[i - 1], cl[rnd(i)]);
  }
  auto t0 = chrono::steady_clock::now();
  int r = solve(0);
  double wall = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
  const char *rs = r == 10 ? "SAT" : r == 20 ? "UNSAT" : r == 1 ? "REJECTED" : r == 2 ? "GIVEUP" : r == 3 ? "WALL" : "UNKNOWN";
  const char *model = "-";
  if (r == 10) {
    bool ok = true;
    for (auto &cl : cnf) {
      bool s = false;
      for (int x : cl) { int v = abs(x); if (asg[v] && valv[v] == (x > 0)) { s = true; break; } }
      if (!s) { ok = false; break; }
    }
    model = ok ? "ok" : "BAD";
  }
  const char *b = strrchr(fn, '/'); b = b ? b + 1 : fn;
  printf("%s result=%s cycles=%.0f model=%s confl=%ld dec=%ld prop=%ld restarts=%ld reduces=%ld "
         "avglen=%.1f minlits=%ld wall=%.2f",
         b, rs, total_cycles(), model, n_confl, n_dec, n_prop, n_restart, n_reduce,
         n_confl ? (double)n_learnlits / n_confl : 0.0, n_minlits, wall);
  for (int i = 0; i < NCAT; i++) printf(" %s=%.0f", catname[i], cyc[i]);
  printf("\n");
  return r == 10 && model[0] == 'B' ? 3 : 0;
}
