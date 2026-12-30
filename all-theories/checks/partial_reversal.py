"""Remark after Proposition 17: reversing the sheets of one of two commuting factors changes no pair correlator
but changes products of odd fields."""
import numpy as np, itertools
rng=np.random.default_rng(5)
n=4;E=4;M=3
def block(seed,rev=False):
    r=np.random.default_rng(seed); b=r.normal(size=(E,n))+.3
    at=np.array([np.roll(b,s,axis=1) for s in range(n)])
    if rev: at=at[:,:,[(-k)%n for k in range(n)]]
    return at
A=block(11);B=block(12);Br=block(12,True)
def corr(A,B,D):
    # state of one block = (rotation of A, rotation of B); n^2 atoms, M blocks
    tot=0; at=np.stack([np.stack([A[i],B[j]]) for i in range(n) for j in range(n)])  # atoms x species x e x k
    S=len(at); idx=np.indices((S,)*M).reshape(M,-1); val=1
    for e in range(E):
        O=0
        for a in range(M):
            for k in range(n):
                s=a+M*k;t=(s+D[e])%(n*M)
                O=O+(at[idx[a],:,e,k]*at[idx[t%M],:,e,t//M]).sum(1)
        val=val*O
    return val.mean()
mx=0;sz=0
for D in itertools.product(range(1,n*M//2+1),repeat=E):
    if rng.random()<.15:
        x,y=corr(A,B,D),corr(A,Br,D); mx=max(mx,abs(x-y)/max(1,abs(x))); sz+=1
print("(i) pair correlators compared:",sz,"max rel. difference %.1e"%mx)
def odd(at,e): # cyclic odd functional
    x=at[:,e,:]; f=lambda y:sum(y[:,i]*y[:,(i+1)%n]*y[:,i]*y[:,(i+1)%n]*y[:,(i+1)%n] for i in range(n))
    return f(x)-f(x[:,[(-k)%n for k in range(n)]])
def ev(e): 
    x=odd(A,0);y=odd(B,e);z=odd(Br,e); return (np.mean(x)*np.mean(y),np.mean(x)*np.mean(z))
print("(ii) <odd_A odd_B>: %.4f versus %.4f"%ev(1))
# (iii) bookkeeping: S3=S3A+S3B, S6 = S6A+S6B+S3A*S3B (tail of a product). E = product state.
E3A,E3B,E6A,E6B=np.mean(odd(A,0)),np.mean(odd(B,1)),.37,-.21
for sgn,name in ((1,'A x B'),(-1,'A x B^rev')):
    E6=E6A+E6B+E3A*sgn*E3B; E3=E3A+sgn*E3B
    # doubled coefficient of degree 6: 2E[S6] - E[S3]^2 (other lower coefficients set to 0)
    D=2*E6-E3**2
    print("(iii) %-10s E[S6]=%.5f  E[S3]=%.5f  doubled D=%.5f  recovered (D+E[S3]^2)/2=%.5f"%(name,E6,E3,D,(D+E3**2)/2))
