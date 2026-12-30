"""Lemma 14 at higher weight: the primary of weight 4 in the even part of a free boson, a pair of weight 3, and
the reality statement in the proof of Lemma 16(b)."""
from tails_weight_four import *   # reuses series code (prints its own output first)
import itertools
print("higher weight")
def series_setup(m):
    return G_same(m),{d:G_diff(m,d) for d in range(1,m)}
def Phi2(v1,v2,GS,GD,m,d):  # v1 on sheet d, v2 on sheet 0 ; dict vectors with states of boson 0
    return sum(c1*c2*Phi([(d,)+x for x in s1]+[(0,)+x for x in s2],GS,GD,m) for s1,c1 in v1.items() for s2,c2 in v2.items())
o=(0,1);t2=(0,2);t3=(0,3)
Pv={(o,o,o,o):mpf(1),(o,t3):mpf(-2),(t2,t2):mpf(3)/2}
def Lm(vec,n):   # L_{-n}, n>0 on Fock space of ONE boson (boson index 0): sum_{k>0} J_{-n-k}J_k + 1/2 sum_{0<k<n} J_{-k}J_{-(n-k)}
    out={}
    for k in range(1,12): out=add(out,cre(ann(vec,0,k),0,n+k))
    for k in range(1,n): out=add(out,cre(cre(vec,0,k),0,n-k),mpf(1)/2)
    return out
one={():mpf(1)}
chk=max([abs(x) for n in (1,2,3,4) for x in L(Pv,n).values()]+[0]); print("A  P is primary:",mp.nstr(chk,3))
H={'1':one,'L-2':Lm(one,2),'L-3':Lm(one,3),'L-4':Lm(one,4),'L-2L-2':Lm(Lm(one,2),2)}
def form(u,v):  # bilinear form: (J_{-k})^T = -J_k ; even number of J's so sign (+)
    tot=0
    for s,c in u.items():
        w=dict(v)
        for a,k in s: w=ann(w,a,k)
        tot+=c*vac(w)*(-1)**len(s)
    return tot
PP=form(Pv,Pv)
e1=e2=0
for m in (2,4):
    GS,GD=series_setup(m)
    for d in range(1,m):
        for nme,hv in H.items(): e1=max(e1,abs(Phi2(Pv,hv,GS,GD,m,d)))
        e2=max(e2,abs(Phi2(Pv,Pv,GS,GD,m,d)-mpf(2*m)**-8/sin(pi*d/m)**8*PP)/abs(mpf(2*m)**-8*PP))
print("A  single slot in H^perp:",mp.nstr(e1,3)," ; P x P pair, rel. error:",mp.nstr(e2,3)," ; (P,P) =",mp.nstr(PP,8))
err=0
for m in (2,4,8):
    for d in range(1,m):
        z=exp(2j*pi*d/m); val=((z/m**2)**3)/((z-1)**6)     # <e+(y_d) e-(y_0)> (y'y')^3 ; bilinear form (e+,e-)=(-1)^3
        err=max(err,abs(val-(-1)*mpf(2*m)**-6/sin(pi*d/m)**6))
print("B  weight 3 pair of e^{+-sqrt6 phi}:",mp.nstr(err,3))
re_=im_=0;big=0
for m in (4,8):
    for d in range(1,m):
        G=G_diff(m,d)
        for a in range(N-1):
            for b in range(N-1-a):
                if (a+b)%2: re_=max(re_,abs(G[a][b].real)); big=max(big,abs(G[a][b]))
                else: im_=max(im_,abs(G[a][b].imag))
print("C  odd degree: |Re| <=",mp.nstr(re_,3)," even degree: |Im| <=",mp.nstr(im_,3)," ; largest odd coefficient",mp.nstr(big,4))
