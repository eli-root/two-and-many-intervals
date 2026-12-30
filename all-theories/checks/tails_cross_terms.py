"""Lemma 15, r = 2, with currents and a coset stress tensor: all 343 states of weight at most four, m = 2 and 4."""
from tails_weight_four import *
print("cross terms")
def allstates(m,w):
    gens=[(i,a,k) for i in range(m) for a in (0,1) for k in range(1,w+1)]; res=[]
    def rec(start,left,cur):
        if left==0: res.append(tuple(cur)); return
        for g in range(start,len(gens)):
            if gens[g][2]<=left: rec(g,left-gens[g][2],cur+[gens[g]])
    rec(0,w,[]); return res
tot=0;worst=0
for m,wmax in ((2,4),(4,4)):
    GS=G_same(m); GD={d:G_diff(m,d) for d in range(1,m)}; a,b=am(m),bm(m)
    for w in range(1,wmax+1):
        for st in allstates(m,w):
            p1=[x for x in st if x[1]==1]; p0=[x for x in st if x[1]==0]
            if any(sum(1 for x in p1 if x[0]==i)%2 for i in range(m)): continue      # not in V
            ex=Phi(list(st),GS,GD,m)
            fW=Phi(p0,GS,GD,m); w1=sum(x[2] for x in p1)          # (U^W, W-part)
            sheets={}
            for x in p1: sheets.setdefault(x[0],[]).append((1,x[2]))
            vecs={i:{tuple(sorted(s)):mpf(1)} for i,s in sheets.items()}
            if w1==0: perp=mpf(1)
            elif w1 in (1,3): perp=mpf(0)
            elif w1==2: perp=a*vac(L(list(vecs.values())[0],2)) if len(vecs)==1 else mpf(0)
            else:
                if len(vecs)==1:
                    v=list(vecs.values())[0]; perp=a*a/2*vac(L(L(v,2),2))+b*vac(L(v,4))
                else:
                    (i,v),(j,u)=vecs.items(); x,y=vac(L(v,2)),vac(L(u,2))         # (omega,v)=<L_2 v>
                    perp=a*a*x*y+mpf(2*m)**-4/sin(pi*(i-j)/m)**4*x*y/(mpf(1)/2)    # orthonormal omega_hat: x*y/(c/2)
            worst=max(worst,abs(ex-fW*perp)); tot+=1
print("states tested",tot,"max error",mp.nstr(worst,4))
