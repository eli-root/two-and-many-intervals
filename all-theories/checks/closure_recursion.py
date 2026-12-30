"""Proposition 20: the recursion that passes from the doubled system to one copy, with random numbers.  A log
checks that only quantities known at that stage are used."""
import numpy as np, itertools
from functools import lru_cache
rng=np.random.default_rng(8)
R2=6; NH=3; NP=3; npt=400
w=rng.normal(size=npt); w/=w.sum()
S=[rng.normal(size=npt) for _ in range(NH)]
low=[[None]+[rng.normal(size=npt) for _ in range(1,R2)] for _ in range(NH)]   # low[a][s], s=1..5, all non-zero (m differs with a)
X=[rng.normal(size=npt) for _ in range(NP)]
val={('S',a):S[a] for a in range(NH)}|{('X',b):X[b] for b in range(NP)}|{('l',a,s):low[a][s] for a in range(NH) for s in range(1,R2)}
def E_true(sym):
    v=w.copy()
    for x in sym: v=v*val[x]
    return v.sum()
reads=[0,0]
@lru_cache(None)
def D(H,L):          # the doubled data; spectators in L are inserted as Y x 1 + 1 x Y
    reads[0]+=1
    T=np.outer(w,w)
    for a in H:
        t=np.add.outer(S[a],S[a])
        for s in range(1,R2): t=t+(-1)**s*np.outer(low[a][R2-s],low[a][s])
        T=T*t
    for b in L: T=T*np.add.outer(val[b],val[b])
    return T.sum()
order_ok=[True]
@lru_cache(None)
def E(H,L):          # H tuple of high labels, L tuple of other symbols (pairs or lower coefficients)
    if not H: reads[1]+=1; return E_true(L)      # allowed: no highs
    tot=D(H,L)
    for ch in itertools.product(range(R2+1),repeat=len(H)):      # 0: copy 1 ; R2: copy 2 ; 0<s<R2 split: low_{2r-s} in copy 1, low_s in copy 2
        for side in itertools.product((0,1),repeat=len(L)):
            H1=[];H2=[];L1=[];L2=[];sg=1;split=0
            for a,c in zip(H,ch):
                if c==0:H1.append(a)
                elif c==R2:H2.append(a)
                else: split+=1; sg*=(-1)**c; L1.append(('l',a,R2-c)); L2.append(('l',a,c))
            for b,q in zip(L,side): (L1 if q==0 else L2).append(b)
            if not split and ((len(H1)==len(H) and len(L1)==len(L)) or (len(H2)==len(H) and len(L2)==len(L))): continue
            for h_,l_ in ((H1,L1),(H2,L2)):
                if not (len(h_)<len(H) or (len(h_)==len(H) and not split and len(l_)<len(L))): order_ok[0]=False
            tot-=sg*E(tuple(H1),tuple(sorted(L1)))*E(tuple(H2),tuple(sorted(L2)))
    return tot/2
worst=0;n=0
tests=[((0,),()),((0,1),()),((0,1,2),()),((0,),(('X',0),('X',1),('X',2))),((0,1),(('X',0),('X',1))),((0,1),(('l',2,3),('X',0))),((0,),(('l',1,1),('l',2,5),('X',0))),((0,1,2),(('X',0),)),((0,1,2),(('l',0,3),))]
for H,L in tests:
    L=tuple(sorted(L)); a=E(H,L); b=E_true([('S',x) for x in H]+list(L)); worst=max(worst,abs(a-b)/max(1e-12,abs(b))); n+=1
print("tests",n,"max rel. error %.1e"%worst,"; order respected:",order_ok[0],"; doubled numbers read",reads[0],", no-high numbers read",reads[1])
