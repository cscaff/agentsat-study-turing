#!/usr/bin/env python3
"""Compare solver20x (XOR phase only) sim output with an exact-detection + Gauss reference
under the hardware caps.
  ls $PWD/sim/gen/xor/*.cnf | MODULE=solver20x CLS=SolverX sim/sim.sh --max-cycles 50000000 --files-from - > /tmp/x.log
  ~/venv/bin/python sim/xor_check.py /tmp/x.log
Reports UNSAT on SAT-labelled files (critical), UNSAT disagreements and row-count differences."""
import sys, re, glob, os
XV, XK, CBD, XR = 512, 7, 8192, 256
START = int(__import__("os").environ.get("START", "0"))  # hardware: clause at cstart needs cstart+1+k <= 8192, cstart starts at 0
def read(p):
    nv=0; cls=[]
    for l in open(p):
        if l[0]=='c': continue
        if l[0]=='p': nv=int(l.split()[2]); continue
        cls.append([int(x) for x in l.split()][:-1])
    return nv, cls
def ref(nv, cls):
    if nv >= XV: return False, 0
    buf=[]; used=START
    for c in cls:
        if 1<=len(c)<=XK and all(abs(x)<XV for x in c) and used+1+len(c)<=CBD:
            buf.append(c); used+=1+len(c)
    groups={}
    for c in buf:
        vs=frozenset(abs(x) for x in c)
        if len(vs)!=len(c): continue
        par=sum(x<0 for x in c)&1
        groups.setdefault((vs,par),set()).add(frozenset(c))
    rows=[]
    for c in buf:
        vs=frozenset(abs(x) for x in c)
        if len(vs)!=len(c): continue
        negs=[x for x in c if x<0]
        if not (len(negs)==0 or (len(negs)==1 and -negs[0]==min(vs))): continue
        if len(groups[(vs,len(negs)&1)])==1<<(len(c)-1) and len(rows)<XR:
            rows.append((vs,1-(len(negs)&1)))
    piv={}
    for vs,r in rows:
        m=0
        for v in vs: m^=1<<v
        while m:
            p=m.bit_length()-1
            if p in piv: pm,pr=piv[p]; m^=pm; r^=pr
            else: piv[p]=(m,r); break
        else:
            if r: return True, len(rows)
    return False, len(rows)
hw={}
for l in open(sys.argv[1]):
    m=re.match(r"(\S+\.cnf) result=(\S+) .*info=(\d+)", l)
    if m: hw[m.group(1)]=(m.group(2), int(m.group(3)))
crit=dis=0; n=0; agree_unsat=0
for p in sorted(glob.glob("sim/gen/xor/*.cnf")):
    b=os.path.basename(p); lab=b.split("_")[-1][:-4]
    r,info=hw.get(b,("MISSING",0)); n+=1
    u,nr=ref(*read(p))
    if lab=="SAT" and r=="UNSAT": crit+=1; print("!!! CRITICAL UNSAT on SAT", b)
    if r not in ("UNSAT","UNKNOWN","REJECTED"): print("odd", b, r, info)
    if r=="REJECTED": print("rejected", b)
    # solver21x: UNSAT info has 0x200000 (xor) / 0x400000 (php); count only the XOR verdict
    hu = bool(info & 0x200000) if (r=="UNSAT" and info & 0x600000) else r=="UNSAT"
    hrows = info & 0xfffff if (info & 0x100000) and not hu else None
    if hu!=u: dis+=1; print("DISAGREE", b, lab, "hw",r,hex(info),"ref", "UNSAT" if u else "noUNSAT", "refrows",nr)
    elif not u and hrows is not None and hrows!=nr: print("rowcount differs", b, hrows, nr)
    agree_unsat+=hu and u
print(f"{n} files, critical={crit}, disagreements={dis}, both-UNSAT={agree_unsat}")
