"""Theta series on replica curves w^n = prod (z - u_i)/(z - v_i).

periods(n, ends, L)  period matrix, from Gauss-Jacobi quadrature with L nodes
ratio(Z, C)          Theta_{E8+E8}/Theta_{D16+} - 1 at the period matrix Z,
                     from theta constants. C bounds the exponents kept in the
                     theta sums, so the error is about exp(-C).
Used by theorem2_numerical.py and section7_three_intervals.py.
Needs mpmath and numpy.
"""
from functools import lru_cache
import mpmath as m
import numpy as np

m.mp.dps = 42


@lru_cache(None)
def nodes(alpha, beta, L):
    x, w = m.gauss_quadrature(L, 'jacobi', alpha, beta)
    return list(zip(x, w))


def periods(n,ends,L):
    N=len(ends)//2
    g=(n-1)*(N-1)
    A,B=m.matrix(g),m.matrix(g)
    for k in range(1,n):
        a=m.mpf(k)/n
        P=sorted((m.mpf(x),a if i%2==0 else 1-a) for i,x in enumerate(ends))
        rho=m.exp(-2j*m.pi*a)
        seg=[]
        for h,((l,b),(r,c)) in enumerate(zip(P,P[1:])):
            mid=(l+r)/2
            R=(r-l)/2
            phase=m.exp(-1j*m.pi*sum(w for z,w in P[h+1:]))
            vals=[0]*(N-1)
            for x,t in nodes(-c,-b,L):
                z=mid+R*x
                weight=t*m.fprod(abs(z-y)**(-u) for y,u in P if y!=l and y!=r)
                for p in range(N-1):
                    vals[p]+=weight
                    weight*=z
            seg.append(m.matrix(vals)*phase*R**(1-b-c))
        row=slice((k-1)*(N-1),k*(N-1))
        for j in range(N-1):
            loop=(m.exp(2j*m.pi*P[2*j+1][1])-1)*seg[2*j]
            arc=-sum(seg[2*j:2*N-2])
            for s in range(n-1):
                col=s*(N-1)+j
                A[row,col]=rho**s*loop
                B[row,col]=(rho**s-rho**(n-1))*arc
    Z=A**-1*B
    err=0
    for i in range(g):
        for j in range(i):
            diff=Z[i,j]-Z[j,i]
            err=max(err,abs(diff-m.nint(diff.real)))
            Z[i,j]=Z[j,i]
    return Z,err



def ratio(Z, C):
    g=Z.rows
    size=1<<g
    H=np.array(Z.tolist(),complex).imag*(np.pi/2)
    U=np.linalg.cholesky(H).T
    T=[0]*size
    a=[0]*g
    @lru_cache(None)
    def factor(i,j,d):
        return m.exp((0.5j if i==j else 1j)*m.pi*Z[i,j]*d)
    count=0
    def visit(i,left,bits,prod0):
        nonlocal count
        if i<0:
            T[bits]+=prod0
            count+=1
            return
        off=sum(U[i,j]*a[j] for j in range(i+1,g))
        limit=left**.5
        lo=int(np.ceil((-limit-off)/U[i,i]))
        hi=int(np.floor((limit-off)/U[i,i]))
        for v in range(lo,hi+1):
            a[i]=v
            term=prod0
            if v:
                for j in range(i,g):
                    if a[j]: term*=factor(i,j,v*a[j])
            visit(i-1,max(0,left-(off+U[i,i]*v)**2),bits|((v&1)<<i),term)
    visit(g-1,C,0,1)
    small=large=0
    for h in range(size):
        f=[T[b]*T[b^h] for b in range(size)]
        for i in range(g):
            s=1<<i
            for b in range(size):
                if b&s:
                    f[b^s],f[b]=f[b^s]+f[b],f[b^s]-f[b]
        for x in f:
            t=x**4
            small+=t
            large+=t*t
    return small**2/(size*large)-1,count
