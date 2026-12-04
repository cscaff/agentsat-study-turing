#!/usr/bin/env python3
"""Write Verilog for the Solver module (or a variant) alone.

Usage: gen_verilog.py [-o out.v] [--module solver] [--cls Solver] [--name solver_top]

The top module gets ports named exactly like the Solver attributes, plus clk/rst.
"""
import argparse, importlib, os, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)

PORTS_IN = ["start", "abort", "nvars", "nclauses", "nlits", "load_valid", "load_data", "model_addr"]
PORTS_OUT = ["idle", "load_ready", "done", "rejected", "result", "info", "model_val"]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("-o", "--out", default=os.path.join(ROOT, "sim", "build", "solver.v"))
    ap.add_argument("--module", default="solver", help="python module to import (repo root on sys.path)")
    ap.add_argument("--cls", default="Solver", help="Elaboratable class name")
    ap.add_argument("--name", default="solver_top", help="Verilog top module name")
    a = ap.parse_args()

    from amaranth.back import verilog
    from amaranth.hdl._ir import PortDirection
    cls = getattr(importlib.import_module(a.module), a.cls)
    dut = cls()
    # `abort` is a C library name; Verilator mangles it, so the port is called abort_in.
    ports = {("abort_in" if p == "abort" else p): (getattr(dut, p), PortDirection.Input if p in PORTS_IN else PortDirection.Output)
             for p in PORTS_IN + PORTS_OUT}
    if hasattr(dut, "dbg_st"):
        ports["dbg_st"] = (dut.dbg_st, PortDirection.Output)
    text = verilog.convert(dut, name=a.name, ports=ports, emit_src=False)
    os.makedirs(os.path.dirname(os.path.abspath(a.out)), exist_ok=True)
    tmp = a.out + ".tmp"
    with open(tmp, "w") as f:
        f.write(text)
    os.replace(tmp, a.out)
    caps = {k: getattr(cls, k, None) for k in ("max_vars", "max_clauses", "max_lits")}
    print(f"wrote {a.out} ({len(text)} bytes) from {a.module}.{a.cls} caps={caps}", file=sys.stderr)


if __name__ == "__main__":
    main()
