"""debug variant: solver21 that stops after the pre-phases (UNSAT or GIVEUP; info = 0x100000 | xor rows | 0x200000 xor-unsat | 0x400000 php-unsat)."""
from solver21 import Solver


class SolverX(Solver):
    dbg_xor_only = 1
