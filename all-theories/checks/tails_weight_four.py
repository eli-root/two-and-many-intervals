"""Lemmas 14 and 15: tails through weight four (one-sheet terms a_m, b_m, pair terms, signs) for the Virasoro
algebra at several central charges and for the even part of two free bosons, on every state of weight four."""
from mpmath import mp, mpf, mpc, pi, sin, exp
from itertools import product, combinations_with_replacement
from math import factorial
mp.dps=30
N=6   # keep powers xi^0..xi^{N-1}
def gser(m):
    # g = ((1+x/2)/(1-x/2))^{1/m}; g'/g = (1/m) /(1-x^2/4)
    g=[mpf(1)]
    h=[ (mpf(1)/4)**(k//2)/m if k%2==0 else mpf(0) for k in range(N+3)]
    for k in range(N+3):
        g.append(sum(h[j]*g[k-j] for j in range(k+1))/(k+1))
    return g
def mul(A,B):
    C=[[mpc(0)]*N for _ in range(N)]
    for i in range(N):
        for j in range(N):
            if A[i][j]!=0:
                for k in range(N-i):
                    for l in range(N-j):
                        C[i+k][j+l]+=A[i][j]*B[k][l]
    return C
def inv(A):
    a0=A[0][0]; B=[[-(A[i][j]/a0) for j in range(N)] for i in range(N)]; B[0][0]=mpc(0)
    R=[[mpc(0)]*N for _ in range(N)]; R[0][0]=mpc(1); P=[r[:] for r in R]
    for _ in range(2*N):
        P=mul(P,B); R=[[R[i][j]+P[i][j] for j in range(N)] for i in range(N)]
    return [[R[i][j]/a0 for j in range(N)] for i in range(N)]
def log2(A):   # log of series with constant term nonzero, constant dropped
    a0=A[0][0]; B=[[A[i][j]/a0 for j in range(N)] for i in range(N)]; B[0][0]=mpc(0)
    R=[[mpc(0)]*N for _ in range(N)]; P=[[mpc(0)]*N for _ in range(N)]; P[0][0]=mpc(1)
    for k in range(1,2*N):
        P=mul(P,B); R=[[R[i][j]+(-1)**(k+1)*P[i][j]/k for j in range(N)] for i in range(N)]
    return R
def G_same(m):
    g=gser(m); P=[[mpc(g[i+j+1]) if i+j+1<len(g) else mpc(0) for j in range(N)] for i in range(N)]
    L=log2(P)
    return [[(i+1)*(j+1)*L[i+1][j+1] if i+1<N and j+1<N and i+j+2<N else mpc(0) for j in range(N)] for i in range(N)]
def G_diff(m,d):
    z=exp(2j*pi*d/m); g=gser(m)
    D=[[mpc(0)]*N for _ in range(N)]
    for i in range(N): D[i][0]+=z*g[i]; D[0][i]-=g[i]
    num=[[z*(i+1)*g[i+1]*(j+1)*g[j+1] for j in range(N)] for i in range(N)]
    I=inv(D); return mul(num,mul(I,I))
def am(m): return (1-mpf(1)/m**2)/12
def bm(m): return (1-mpf(1)/m**4)/480
# ---- C
print("C  pair term:", max(abs((G_diff(m,d)[0][0])**r-(-1)**r*mpf(2*m)**(-2*r)/sin(pi*d/m)**(2*r)) for m in (2,4,8) for d in range(1,m) for r in range(1,7)))
# ---- A : Virasoro.  <T(x)T(y)> with x,y on sheets i,j in coordinate xi:
#  same sheet: (c/2) G(x,y)^2 + (c/12)^2 S(x)S(y),  G = g'g'/(g-g)^2 = 1/(x-y)^2 + Greg ;  S = {g,xi}=6*Greg(x,x)
def schw(m):
    G=G_same(m); s=[mpc(0)]*N
    for i in range(N):
        for j in range(N):
            if i+j<N-2: s[i+j]+=6*G[i][j]
    return s
def phiV(m,c):
    """returns Phi(L_{-2}1), Phi(L_{-4}1), Phi(L_{-2}L_{-2}1), list Phi(L_{-2}|_i L_{-2}|_j)"""
    G=G_same(m); s=schw(m)
    one=[c/12*x for x in s]                       # T(xi) one-point = sum xi^{p-2} Phi(L_{-p}1)
    # coefficient x^0 y^0 of (c/2)(1/(x-y)^2+Greg)^2 for |x|>|y|: 1/(x-y)^4 has only negative x powers -> 0;
    # 2 Greg/(x-y)^2 : 1/(x-y)^2=sum (k+1) y^k x^{-k-2}; need x^{k+2}y^{-k} -> only k=0: 2*Greg[2][0]; Greg^2 -> Greg[0][0]^2
    t22=c/2*(2*G[2][0]+G[0][0]**2)+one[0]**2
    two=[c/2*G_diff(m,d)[0][0]**2+one[0]**2 for d in range(1,m)]
    return one[0],one[2],t22,two
err=0
for m in (2,4,8,16):
    a,b=am(m),bm(m)
    for c in (mpf(1)/2,mpf(1),mpf(8),mpf(24),mpf(32)):
        p2,p4,p22,two=phiV(m,c)
        # predictions: U2=a T ; U4 = a^2/2 T^2 + b L_{-4} + (2m)^{-4} csc^4 * (2/c) omega_i omega_j
        e=[p2-a*c/2, p4-(a*a/2*3*c+b*(5*c)), p22-(a*a/2*(8+c)*c/2+b*3*c)]
        # (1,L2 L2 L_{-4}1): L2L_{-4}1=6 L_{-2}1 -> 6*c/2=3c ;  (1,L4L_{-4}1)=c/12*(64-4)=5c ; (1,L2^2L_{-2}^2 1)=(8+c)c/2 ; (1,L4L_{-2}^21)=3c
        e+= [two[d-1]-(a*a*(c/2)**2+mpf(2*m)**-4/sin(pi*d/m)**4*(c/2)) for d in range(1,m)]
        err=max(err,max(abs(x) for x in e))
print("A  Virasoro, m=2,4,8,16, c=1/2,1,8,24,32: max error",mp.nstr(err,5))
# ---- B : Gaussian correlator on Fock states versus prediction
K=2
def pairings(l):
    if not l: yield []; return
    for k in range(1,len(l)):
        for r in pairings(l[1:k]+l[k+1:]): yield [(l[0],l[k])]+r
def Phi(st,GS,GD,m):      # st: list of (sheet, boson, mode)
    if len(st)%2: return mpc(0)
    tot=mpc(0)
    for P in pairings(list(range(len(st)))):
        v=mpc(1)
        for p,q in P:
            i,a,k=st[p]; j,b,l=st[q]
            if a!=b: v=mpc(0);break
            v*= GS[k-1][l-1] if i==j else GD[(i-j)%m][k-1][l-1]
        tot+=v
    return tot
# Fock space operators for the prediction: vector = dict{tuple sorted of (boson,mode): coeff} on one sheet
def ann(vec,a,k):         # J^a_k, k>0
    out={}
    for s,c in vec.items():
        n=s.count((a,k))
        if n:
            t=list(s); t.remove((a,k)); t=tuple(t); out[t]=out.get(t,0)+c*n*k
    return out
def cre(vec,a,k):
    out={}
    for s,c in vec.items():
        t=tuple(sorted(s+((a,k),))); out[t]=out.get(t,0)+c
    return out
def add(x,y,f=1):
    z=dict(x)
    for s,c in y.items(): z[s]=z.get(s,0)+f*c
    return z
def L(vec,n):             # L_n, n>0 on neutral Fock space
    out={}
    for a in range(K):
        for k in range(1,n):                 # both annihilate
            out=add(out,ann(ann(vec,a,k),a,n-k),mpf(1)/2)
        for k in range(1,12):                # J_{-k}J_{n+k}
            out=add(out,cre(ann(vec,a,n+k),a,k))
    return out
vac=lambda v: v.get((),0)
def states(w):
    res=[]
    def rec(w,mn,cur):
        if w==0: res.append(tuple(cur));return
        for a in range(K):
            for k in range(1,w+1):
                if (a,k)>=mn: rec(w-k,(a,k),cur+[(a,k)])
    rec(w,(0,0),[]); return [s for s in res if len(s)%2==0]
def ip(u,v):              # bilinear form on V_2 (products of two J_{-1}): (J^aJ^b,J^cJ^d)
    (a,_),(b,_)=u; (c,_),(d,_)=v
    return (a==c)*(b==d)+(a==d)*(b==c)
worst=0; cnt=0; big=0
for m in (2,4,8):
    GS=G_same(m); GD={d:G_diff(m,d) for d in range(1,m)}; a,b=am(m),bm(m)
    for s in states(2):
        worst=max(worst,abs(Phi([(0,)+x for x in s],GS,GD,m)-a*vac(L({s:1},2)))); cnt+=1
    for s in states(3):
        worst=max(worst,abs(Phi([(0,)+x for x in s],GS,GD,m))); cnt+=1
    for s in states(4):
        v={s:1}; pred=a*a/2*vac(L(L(v,2),2))+b*vac(L(v,4))
        ex=Phi([(0,)+x for x in s],GS,GD,m); worst=max(worst,abs(ex-pred)); big=max(big,abs(ex)); cnt+=1
    for s,u in product(states(2),repeat=2):
        for d in range(1,m):
            pred=a*a*vac(L({s:1},2))*vac(L({u:1},2))+mpf(2*m)**-4/sin(pi*d/m)**4*ip(s,u)
            ex=Phi([(d,)+x for x in s]+[(0,)+x for x in u],GS,GD,m); worst=max(worst,abs(ex-pred)); cnt+=1
print("B  Z2-orbifold of",K,"bosons, m=2,4,8:",cnt,"state checks, max error",mp.nstr(worst,5)," (largest value",mp.nstr(big,5),")")
