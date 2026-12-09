from solver1 import Solver
class SolverNR(Solver):
    dbg_nored = 1
    reduce_first = 2000000000
class SolverFR(Solver):
    reduce_first = 30
    reduce_inc = 5

class SolverSA(Solver):
    arena_limit = 2500

class SolverHI(Solver):
    astart = 32000

class SolverX(Solver):
    astart = 4
    arena_limit = 9000

class SolverCK(Solver):
    dbg_chk = 1

class SolverIV(Solver):
    dbg_inv = 1

class SolverW(Solver):
    dbg_w = 1

class SolverSH(Solver):
    dbg_sh = 1

class SolverL3(Solver):
    dbg_len3 = 1
class SolverL3W(Solver):
    dbg_len3 = 1
    dbg_w = 1

class SolverA4(Solver):
    dbg_a4 = 1

class SolverP(Solver):
    def __init__(self):
        super().__init__()
        from amaranth import Signal
        self.dbg_st = Signal(8)

import solver2
class Solver2P(solver2.Solver):
    def __init__(self):
        super().__init__()
        from amaranth import Signal
        self.dbg_st = Signal(8)

import solver3
class Solver3P(solver3.Solver):
    def __init__(self):
        super().__init__()
        from amaranth import Signal
        self.dbg_st = Signal(8)

import solver6
class Solver6SA(solver6.Solver):
    arena_limit = 3000
    reduce_first = 50
    reduce_inc = 10

import solver7
class Solver7T(solver7.Solver):
    renorm_at = 3000

import solver8
class Solver8T(solver8.Solver):
    renorm_at = 3000
    arena_limit = 6000
    reduce_first = 100

import solver9
class Solver9T(solver9.Solver):
    renorm_at = 3000
    arena_limit = 6000
    reduce_first = 100

import solver10
class Solver10T(solver10.Solver):
    renorm_at = 3000
    arena_limit = 6000
    reduce_first = 100

import solver11
class Solver11T(solver11.Solver):
    resc_at = 3
    resc_shift = 2
    arena_limit = 6000
    reduce_first = 100

import solver12
class Solver12T(solver12.Solver):
    resc_at = 3
    resc_shift = 2
    arena_limit = 6000
    reduce_first = 100
    slice_bits = 7
class Solver12S(solver12.Solver):
    slice_bits = 4
    dbg_sls_only = 1
class Solver12SP(solver12.Solver):
    dbg_sls_only = 1
    slice_bits = 4
    def __init__(self):
        super().__init__()
        from amaranth import Signal
        self.dbg_st = Signal(8)

import solver13
class Solver13T(solver13.Solver):
    resc_at = 3
    resc_shift = 2
    arena_limit = 6000
    reduce_first = 100
    slice_bits = 7
class Solver13S(solver13.Solver):
    slice_bits = 4
    dbg_sls_only = 1
class Solver13SP(Solver13S):
    def __init__(self):
        super().__init__()
        from amaranth import Signal
        self.dbg_st = Signal(8)

import solver14
class Solver14T(solver14.Solver):
    resc_at = 3
    resc_shift = 2
    arena_limit = 6000
    reduce_first = 100
    slice_bits = 7
class Solver14S(solver14.Solver):
    slice_bits = 4
    dbg_sls_only = 1
class Solver14NS(solver14.Solver):
    occ_split = False
    sls_maxl = 8192

import solver15
class Solver15T(solver15.Solver):
    resc_at = 3
    resc_shift = 2
    arena_limit = 6000
    reduce_first = 100
    slice_bits = 7

import solver16
class Solver16P(solver16.Solver):
    def __init__(self):
        super().__init__()
        from amaranth import Signal
        self.dbg_st = Signal(8)

import solver17
class Solver17T(solver17.Solver):
    resc_at = 3
    resc_shift = 2
    arena_limit = 6000
    reduce_first = 100
    slice_bits = 7
class Solver17S(solver17.Solver):
    slice_bits = 4
    dbg_sls_only = 1
class Solver17P(solver17.Solver):
    def __init__(self):
        super().__init__()
        from amaranth import Signal
        self.dbg_st = Signal(8)

import solver18
class Solver18T(solver18.Solver):
    resc_at = 3
    resc_shift = 2
    arena_limit = 6000
    reduce_first = 100
    slice_bits = 7
class Solver18S(solver18.Solver):
    slice_bits = 4
    dbg_sls_only = 1
class Solver17W(solver17.Solver):
    slice_bits = 7
class Solver18W(solver18.Solver):
    slice_bits = 7
class Solver18SP(solver18.Solver):
    slice_bits = 4
    dbg_sls_only = 1
    def __init__(self):
        super().__init__()
        from amaranth import Signal
        self.dbg_st = Signal(8)

import solver19a
class Solver19aT(solver19a.Solver):
    resc_at = 3
    resc_shift = 2
    arena_limit = 6000
    reduce_first = 100
    slice_bits = 7
class Solver19aS(solver19a.Solver):
    slice_bits = 4
    dbg_sls_only = 1
class Solver19aW(solver19a.Solver):
    slice_bits = 7

import solver19
class Solver19T(solver19.Solver):
    resc_at = 3
    resc_shift = 2
    arena_limit = 6000
    reduce_first = 100
    slice_bits = 7
class Solver19S(solver19.Solver):
    slice_bits = 4
    dbg_sls_only = 1
class Solver19W(solver19.Solver):
    slice_bits = 7
class Solver19SP(Solver19S):
    def __init__(self):
        super().__init__()
        from amaranth import Signal
        self.dbg_st = Signal(8)
class Solver19aSP(Solver19aS):
    def __init__(self):
        super().__init__()
        from amaranth import Signal
        self.dbg_st = Signal(8)
class Solver19aH(Solver19aS):
    dbg_stop_flips = 1000000
class Solver19H(Solver19S):
    dbg_stop_flips = 1000000
class Solver19aH100(Solver19aS):
    dbg_stop_flips = 100
class Solver19H100(Solver19S):
    dbg_stop_flips = 100
class Solver19aH3000(Solver19aS):
    dbg_stop_flips = 3000
class Solver19H3000(Solver19S):
    dbg_stop_flips = 3000
class Solver19aH100000(Solver19aS):
    dbg_stop_flips = 100000
class Solver19H100000(Solver19S):
    dbg_stop_flips = 100000

import solver21
class Solver21T(solver21.Solver):
    resc_at = 3
    resc_shift = 2
    arena_limit = 6000
    reduce_first = 100
    slice_bits = 7

import solver23
class Solver23T(solver23.Solver):
    resc_at = 3
    resc_shift = 2
    arena_limit = 6000
    reduce_first = 100
    slice_bits = 7
