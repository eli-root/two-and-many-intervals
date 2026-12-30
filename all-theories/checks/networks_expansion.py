"""Proposition 17: the expansion of pair-field correlators into networks, against exact enumeration, and the
partitions that have the same cycles as the complete graph K4 (exactly two).  The last line of the first test
violates M > sum|d| on purpose and must fail."""
import numpy as np, itertools, sys
from functools import lru_cache
from math import factorial
rng=np.random.default_rng(1)
def setparts(l):
    if not l: yield []; return
    a,rest=l[0],l[1:]
    for p in setparts(rest):
        yield [[a]]+p
        for i in range(len(p)): yield p[:i]+[[a]+p[i]]+p[i+1:]
def run(n,M,A,E,d,h):
    # atoms: phi[al,e,k]; rotated versions
    base=rng.normal(size=(A,E,n))+0.7
    w=rng.random(A); w/=w.sum()
    atoms=np.array([np.roll(base[a],s,axis=1) for a in range(A) for s in range(n)]); pw=np.array([w[a]/n for a in range(A) for s in range(n)])
    S=len(atoms)
    # brute force: sum over all S^M block states
    idx=np.indices((S,)*M).reshape(M,-1)            # M x S^M
    prob=np.prod(pw[idx],axis=0)
    val=np.ones(idx.shape[1])
    for e in range(E):
        D=(d[e]+M*h[e])%(n*M); O=0
        for a in range(M):
            for k in range(n):
                s=a+M*k; t=(s+D)%(n*M)
                O=O+atoms[idx[a],e,k]*atoms[idx[t%M],e,t//M]
        val=val*O
    brute=(val*prob).sum()
    # cumulants of one block; half edges (e,0)=tail,(e,1)=head
    @lru_cache(None)
    def mom(key):   # key: tuple of (e,k)
        v=pw.copy()
        for e,k in key: v=v*atoms[:,e,k]
        return v.sum()
    @lru_cache(None)
    def cum(key):
        key=list(key)
        if len(key)==1: return mom(tuple(key))
        # cumulant recursion: m(X)=sum_{B contains first} k(B) m(X\B)
        tot=mom(tuple(key)); first=key[0]; rest=key[1:]
        for r in range(len(rest)):
            for c in itertools.combinations(range(len(rest)),r):
                B=(first,)+tuple(rest[i] for i in c); R=tuple(rest[i] for i in range(len(rest)) if i not in c)
                tot-=cum(B)*mom(R)
        return tot
    he=[(e,s) for e in range(E) for s in (0,1)]
    total=0; used=0
    for P in setparts(he):
        lab={x:i for i,b in enumerate(P) for x in b}; V=len(P)
        # potentials over Z ; consistency over Z (M is larger than sum|d|)
        pot=[None]*V; ok=True; comp=0
        for r in range(V):
            if pot[r] is None:
                comp+=1; pot[r]=0; st=[r]
                while st and ok:
                    v=st.pop()
                    for e in range(E):
                        a,b=lab[(e,0)],lab[(e,1)]
                        if a==v:
                            if pot[b] is None: pot[b]=pot[a]+d[e]; st.append(b)
                            elif pot[b]!=pot[a]+d[e]: ok=False
                        if b==v and ok:
                            if pot[a] is None: pot[a]=pot[b]-d[e]; st.append(a)
                            elif pot[b]!=pot[a]+d[e]: ok=False
            if not ok: break
        if not ok: continue
        used+=1; W=0
        for ks in itertools.product(range(n),repeat=E):
            t=1.
            for b in P:
                t*=cum(tuple(sorted((e,(ks[e]+(h[e] if s else 0))%n) for e,s in b)))
                if t==0: break
            W+=t
        total+=M**comp*W
    return brute,total,used
print("formula (graph sum with rotations, wrap-around, <phi> != 0) versus brute force; needs M > sum|d| (last line has M = sum|d| on purpose and must fail)")
for (n,M,A,d,h) in [(2,7,2,(1,2,-3),(1,0,1)),(3,6,2,(1,1,-2),(1,2,2)),(3,7,2,(2,-3,1),(2,1,0)),(4,5,1,(1,1,-2),(3,1,2)),(2,9,1,(1,2,-3,2),(1,1,0,1)),(3,8,1,(1,2,-3,1),(1,2,2,1)),(3,7,1,(1,2,-3,1),(1,2,2,1))]:
    if (A*n)**M>3e6: print('skip',n,M,A); continue
    b,t,u=run(n,M,A,len(d),d,h); print(f" n={n} M={M} atoms={A} d={d} h={h}: brute {b:.12g} graphs {t:.12g} rel.err {abs(b-t)/abs(b):.1e} (graphs used {u})")
# ----- uniqueness for K4 and K4 with one doubled edge
def count_same_space(edges,u):
    """edges=(tail,head), u generic integer labels. enumerate consistent partitions with weighted union-find, keep those with D_G=D_G0."""
    E=len(edges); d=[u[b]-u[a] for a,b in edges]
    import fractions
    def rank_space(P):   # basis of D_G as row space
        V=len(P); lab={x:i for i,b in enumerate(P) for x in b}
        B=np.zeros((V,E))
        for e in range(E): B[lab[(e,1)],e]+=1; B[lab[(e,0)],e]-=1
        return B
    B0=np.zeros((max(max(e) for e in edges)+1,E))
    for e,(a,b) in enumerate(edges): B0[b,e]+=1; B0[a,e]-=1
    r0=np.linalg.matrix_rank(B0)
    he=[(e,s) for e in range(E) for s in (0,1)]
    res=[];cnt=[0]
    sys.setrecursionlimit(10000)
    # blocks carry (component id, potential); relabel naively (small sizes)
    def rec(i,blocks,comp,pot):
        # blocks: list of lists ; comp[b], pot[b]
        if i==len(he):
            cnt[0]+=1
            V=len(blocks); c=len(set(comp))
            if V-c==r0:
                B=rank_space(blocks)
                if np.linalg.matrix_rank(np.vstack([B0,B]))==r0: res.append([list(b) for b in blocks])
            return
        e,s=he[i]
        if s==0:
            for b in range(len(blocks)):
                blocks[b].append(he[i]); rec(i+1,blocks,comp,pot); blocks[b].pop()
            new=max(comp)+1 if comp else 0
            blocks.append([he[i]]); rec(i+1,blocks,comp+[new],pot+[0]); blocks.pop()
        else:
            t=next(b for b in range(len(blocks)) if (e,0) in blocks[b]); target=pot[t]+d[e]
            for b in range(len(blocks)):
                if comp[b]==comp[t]:
                    if pot[b]!=target: continue
                    blocks[b].append(he[i]); rec(i+1,blocks,comp,pot); blocks[b].pop()
                else:
                    sh=target-pot[b]; cb=comp[b]
                    comp2=[comp[t] if x==cb else x for x in comp]; pot2=[p+sh if x==cb else p for p,x in zip(pot,comp)]
                    # two blocks of merged components at equal potential stay different blocks (allowed)
                    blocks[b].append(he[i]); rec(i+1,blocks,comp2,pot2); blocks[b].pop()
            blocks.append([he[i]]); rec(i+1,blocks,comp+[comp[t]],pot+[target]); blocks.pop()
    rec(0,[],[],[])
    return cnt[0],res
K4=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
c,res=count_same_space(K4,[0,1000,10010,100300])
print("K4: consistent partitions",c,"; with the same gradient space:",len(res))
for P in res: print("   ",[["%d%s"%(e,'th'[s]) for e,s in b] for b in P])
