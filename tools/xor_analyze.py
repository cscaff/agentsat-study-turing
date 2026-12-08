"""Detect XOR constraints in a CNF (complete 2^(k-1) clause groups) and run GF(2) elimination.
Dev/analysis tool only. Usage: python tools/xor_analyze.py NAME..."""
import lzma, sys, itertools
def read(path):
    cls=[]; cur=[]
    for l in lzma.open(path,'rt'):
        if not l.strip() or l[0] in 'cp%': continue
        for t in l.split():
            v=int(t)
            if v==0: cls.append(cur); cur=[]
            else: cur.append(v)
    return cls
def xors(cls):
    groups={}
    for c in cls:
        vs=tuple(sorted(set(abs(x) for x in c)))
        if len(vs)!=len(c): continue
        neg=sum(1 for x in c if x<0)&1
        groups.setdefault((vs,neg),set()).add(frozenset(c))
    out=[]; covered=0
    for (vs,neg),s in groups.items():
        k=len(vs)
        if k>=2 and len(s)==2**(k-1):
            # clause with neg-count parity p excludes assignment where all lits false;
            # all such clauses <=> XOR(vars) = rhs where rhs = 1 if neg parity even... compute directly
            # all-false assignment of clause: x=0 for pos lit, x=1 for neg lit => sum = #neg. Excluded parity = neg.
            rhs = 1-neg  # allowed parity
            out.append((vs,rhs)); covered+=len(s)
    return out,covered
def gauss(xs,nv):
    rows=[]
    for vs,rhs in xs:
        m=0
        for v in vs: m|=1<<v
        rows.append(m|(rhs<<0) if False else (m,rhs))
    piv={}
    for m,r in rows:
        while m:
            p=m.bit_length()-1
            if p in piv: pm,pr=piv[p]; m^=pm; r^=pr
            else: piv[p]=(m,r); break
        else:
            if r: return 'INCONSISTENT'
    return 'consistent rank %d'%len(piv)
for n in sys.argv[1:]:
    cls=read(f'/srv/instances/{n}.cnf.xz'); nv=max(abs(x) for c in cls for x in c)
    xs,cov=xors(cls)
    ks=sorted(set(len(v) for v,_ in xs))
    print(n,'vars',nv,'clauses',len(cls),'xors',len(xs),'covered',cov,'of',len(cls),'k',ks,gauss(xs,nv))
