"""debug variant: solver22 that stops after the pre-phases (see solver21x.py)."""
from solver22 import Solver


class SolverX(Solver):
    dbg_xor_only = 1
