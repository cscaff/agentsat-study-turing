"""debug variant: solver20 that stops after the XOR pre-phase (GIVEUP, info = 0x100000 | rows)."""
from solver20 import Solver


class SolverX(Solver):
    dbg_xor_only = 1
