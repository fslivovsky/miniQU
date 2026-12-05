#!/usr/bin/env python3
"""Random synthesis-style QCIR instances for tests/fuzz_expand.sh:
  exists X forall U . template(X, U) == target(U)
The template is a small network whose nodes choose, by the variables X, among
and/or gates over earlier signals; the target is a random function of U or the
template under fixed choices (possibly negated).  Usage: qcir_synth.py SEED"""
import sys, random, itertools
seed=int(sys.argv[1]); r=random.Random(seed)
nu=r.randint(2,4); nodes=r.randint(1,4)
nid=[0]; lines=[]; X=[]; 
def new(): nid[0]+=1; return nid[0]
U=[new() for _ in range(nu)]
gates=[]
def gate(kind, kids):
    g=('g',len(gates)); gates.append((kind,kids)); return g
# target: random function of U as DNF (or of a simpler structured function)
if r.random()<0.5:
    minterms=[m for m in itertools.product([0,1],repeat=nu) if r.random()<0.5]
else:
    # realisable: build target from the same kind of template with random choices
    minterms=None
signals=[('v',u) for u in U]
def neg(s): return ('n',s)
sel_all=[]
impl=list(signals)
truth=None
choice_fixed=[]
for j in range(nodes):
    opts=[]
    cands=[]
    for a,b in itertools.combinations(range(len(impl)),2):
        for op in ('and','or'):
            for na in (0,1):
                cands.append((a,b,op,na))
    r.shuffle(cands); cands=cands[:r.randint(2,6)]
    terms=[]
    for (a,b,op,na) in cands:
        x=('x',len(X)); X.append(x)
        sa=impl[a] if not na else neg(impl[a])
        t=gate(op,[sa,impl[b]])
        terms.append(gate('and',[x,t]))
    impl.append(gate('or',terms))
    choice_fixed.append(cands[0])
out_impl=impl[-1]
if minterms is None:
    # target = the template with the first choice at every node
    tsig=list(signals)
    for (a,b,op,na) in choice_fixed:
        sa=tsig[a] if not na else neg(tsig[a])
        tsig.append(gate(op,[sa,tsig[b]]))
    target=tsig[-1]
    if r.random()<0.3: target=neg(target)
else:
    ms=[gate('and',[signals[i] if bit else neg(signals[i]) for i,bit in enumerate(m)]) for m in minterms]
    target=gate('or',ms) if ms else gate('or',[])
eq=gate('or',[gate('and',[out_impl,target]),gate('and',[neg(out_impl),neg(target)])])
# number variables: X first
xnum={}
names={}
base=nu
for i,x in enumerate(X): xnum[x]=base+i+1
gbase=base+len(X)
def lit(s):
    if s[0]=='n': return -lit(s[1])
    if s[0]=='v': return s[1]
    if s[0]=='x': return xnum[s]
    return gbase+s[1]+1
print('#QCIR-G14'); print('exists(%s)'%', '.join(str(xnum[x]) for x in X)); print('forall(%s)'%', '.join(map(str,U))); print('output(%d)'%lit(eq))
for i,(kind,kids) in enumerate(gates):
    print('%d = %s(%s)'%(gbase+i+1, kind, ', '.join(str(lit(k)) for k in kids)))
