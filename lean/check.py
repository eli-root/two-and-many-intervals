"""Small numerical and finite checks only. This file is independent of the Lean build."""
from itertools import product, combinations
import numpy as np
def is3(vs,edges):
    for cut in combinations(vs,2):
        rem=set(vs)-set(cut)
        reached={min(rem)}
        for _ in vs:
            if rem==reached: break
            for u,v in edges:
                if u in rem and v in rem and (u in reached or v in reached):
                    reached.update([u,v])
        assert rem==reached
for n in range(3,10):
    for v,tree,shift in [(2,[(0,1)],[(1,0),(0,1)]),
       (4,[(0,1),(1,2),(2,3)],[(0,1),(1,0),(2,3),(3,2)]),
       (4,[(0,1),(0,2),(0,3)],[(1,2),(2,3),(3,1)])]:
        is3(list(product(range(n),range(v))),[((i,a),((i+d)%n,b)) for i in range(n)
            for d,l in enumerate([tree,shift]) for a,b in l])
T=np.arange(8).reshape((2,2,2))-3
g=np.array([[0,1],[-1,0]])
U=np.einsum('ij,jkl->ikl',g,T)
def matrix(t):
    return np.einsum('kbi,kaj->iajb',t,t).reshape((4,4))
for n in range(1,9):
    assert np.trace(np.linalg.matrix_power(matrix(T),n))==np.trace(np.linalg.matrix_power(matrix(U),n))
assert np.trace(matrix(T))==(T*T).sum()
print("A and B: 21 lifts survive every double deletion, signed rotation and 8 traces OK")
n=10
S=(n*n-1)/3
hs=[0,0.5,2]
s=np.r_[0,1/np.sin(np.arange(1,n)*np.pi/n)**2]
def star(u,v):
    def one(f,g,h):
        return np.array([sum(f[j]*g[(d-j)%n] for j in range(n)) for d in range(n)])+h*(f[0]*g+g[0]*f-f*g)
    return np.r_[np.concatenate([one(u[i*n:i*n+n],v[i*n:i*n+n],h) for i,h in enumerate(hs)]),u[-1]*v[-1]]
y=np.r_[np.concatenate([np.r_[-S/(1+h),s[1:]] for h in hs]),-S]
def project(x):
    for i,h in enumerate(hs):
        a=x[i*n:i*n+n]
        a[:]=(a+np.roll(a[::-1],1))/2
        a[0]=-sum(a[1:])/(1+h)
    return x
basis=[y/np.linalg.norm(y)]
for v in basis:
    for u in list(basis):
        w=project(star(u,v))
        for _ in range(2):
            for b in basis: w-=np.dot(w,b)*b
        if np.linalg.norm(w)>1e-8: basis.append(w/np.linalg.norm(w))
for j in range(1,5):
    x=np.zeros(n)
    x[j]=x[n-j]=1
    x[n//2]=-2
    z=np.r_[np.tile(x,len(hs)),0]
    assert np.linalg.norm(np.array(basis).T@(basis@z)-z)<1e-8
print("C: projected numerical word span at n=10, h=0,1/2,2 has dimension",len(basis),"and contains four requested vectors")
q=0.4
a=np.arange(-15,16)*2
p=q**(a*a/2);p/=p.sum()
phi=lambda t: sum(p*np.exp(1j*t*a))
assert abs(phi(np.pi)-1)<1e-12 and abs(phi(.5)-phi(-.5))<1e-12
print("D: truncated 2Z discrete Gaussian, reflection and dual period pi OK")
