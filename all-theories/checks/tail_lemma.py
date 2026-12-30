"""Lemma 19: the connected functional of the tail, and an isometry that commutes with rho and mixes all sheets
leaves the doubled tail unchanged.  One that commutes with sigma+sigma instead does not."""
import numpy as np
rng=np.random.default_rng(3)
n=8; dfl=2; N=2*n
# rho on 2n sheets: copy 1: i->i+1, copy 2: i->i-1
rho=[(i+1)%n for i in range(n)]+[n+(i-1)%n for i in range(n)]
sig2=[(i+1)%n for i in range(n)]+[n+(i+1)%n for i in range(n)]
def power(p,k):
    q=list(range(len(p)))
    for _ in range(k): q=[p[x] for x in q]
    return q
# ---------- (i) three quasi-primaries of weights h, position factor P, random "colour" vectors on 2n sheets
def P(h,y):
    a,b,c=h; return (y[0]-y[1])**(-(a+b-c))*(y[0]-y[2])**(-(a+c-b))*(y[1]-y[2])**(-(b+c-a))
err=0
for h in [(1,1,1),(1,2,2),(2,2,2),(3,3,2),(1,3,3)]:
    for m in (2,4,8):
        tau=power(rho,n//m); z=np.exp(2j*np.pi/m); v=rng.normal(size=(3,N)); eta=np.array([.05,-.07,.11+.02j])
        seen=set(); direct=0
        for s0 in range(N):
            if s0 in seen: continue
            cyc=[s0]
            while tau[cyc[-1]]!=s0: cyc.append(tau[cyc[-1]])
            seen|=set(cyc)
            for j1 in range(m):
                for j2 in range(m):
                    for j3 in range(m):
                        y=[z**j1*(1+eta[0]),z**j2*(1+eta[1]),z**j3*(1+eta[2])]
                        direct+=v[0][cyc[j1]]*v[1][cyc[j2]]*v[2][cyc[j3]]*z**(j1*h[0]+j2*h[1]+j3*h[2])*P(h,y)
        res=0
        for j2 in range(m):
            for j3 in range(m):
                t2=power(tau,j2); t3=power(tau,j3)      # (tau^{-j}v)(s)=v(tau^j s)
                y=[1+eta[0],z**j2*(1+eta[1]),z**j3*(1+eta[2])]
                res+=z**(j2*h[1]+j3*h[2])*P(h,y)*sum(v[0][s]*v[1][t2[s]]*v[2][t3[s]] for s in range(N))
        err=max(err,abs(res-direct)/abs(direct))
print("(i) resummation formula, 5 weight triples, m=2,4,8: max rel. error %.1e"%err)
# ---------- (ii),(iii) free bosons
def orth_commuting(perms):
    X=rng.normal(size=(N*dfl,N*dfl)); 
    Rs=[]
    for p in perms:
        M=np.zeros((N,N)); 
        for i in range(N): M[p[i],i]=1
        Rs.append(np.kron(M,np.eye(dfl)))
    R=Rs[0]; Y=0; Q=np.eye(N*dfl)
    for _ in range(n): Y=Y+Q@X@Q.T; Q=Q@R
    u,_,vt=np.linalg.svd(Y); return u@vt
K=6
def coeffs(m,d):
    rad=.4;q=48;t=rad*np.exp(2j*np.pi*np.arange(q)/q);t2=.75*t
    g=lambda x:((1+x/2)/(1-x/2))**(1/m); dg=lambda x:g(x)/(m*(1-x*x/4)); z=np.exp(2j*np.pi*d/m)
    x=t[:,None];y=t2[None,:]
    f=z*dg(x)*dg(y)/(z*g(x)-g(y))**2-(1/(x-y)**2 if d%m==0 else 0)
    c=np.fft.fft2(f)/q**2
    return np.array([[c[a,b]/(rad**a*(.75*rad)**b) for b in range(K)] for a in range(K)])
def tail(m,perm):
    tau=power(perm,n//m); G=np.zeros((K,K,N,N),complex); C=[coeffs(m,d) for d in range(m)]
    for s in range(N):
        t=s
        for j in range(m): G[:,:,t,s]=C[j]; t=tau[t]
    return G
al=orth_commuting([rho]); be=orth_commuting([sig2])
print("    |alpha| block copy1->copy2 norm %.2f (alpha really mixes copies), largest entry %.2f"%(np.linalg.norm(al[N//2*dfl:,:N//2*dfl]),abs(al).max()))
for m in (2,4,8):
    G=tail(m,rho); e1=e2=odd=0
    for a in range(K):
        for b in range(K):
            g=np.kron(G[a,b],np.eye(dfl)); e1=max(e1,abs(al.T@g@al-g).max()); e2=max(e2,abs(be.T@g@be-g).max())
            if (a+b)%2: odd=max(odd,abs(g).max())
    print(" m=%d: (ii) alpha commuting with rho: change of doubled tail %.1e ; (iii) commuting with sigma+sigma: %.1e ; odd part of tail %.1e"%(m,e1,e2,odd))
