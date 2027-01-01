"""Lower bounds from the 305 wall certificates at one lattice, exact. See Section S2.19 for the definition and the proof.
Selling parameters p in edge order 01,02,03,12,13,23 as Fractions.
L_bal(p): the criterion of Proposition S2.13 solved for T0. Bound for balanced cells of the lattice.
L_all(p): the same tests without the balance condition. Bound for every cell of the lattice.
Both use every certificate in every naming: the 24 orders of the given superbase and of all superbases at most two Selling moves away."""
import sys
from fractions import Fraction as Q
from itertools import combinations,permutations
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
sys.dont_write_bytecode=True
LATTICE=Path(__file__).resolve().parents[1]/'lattice'
sys.path.insert(0,str(LATTICE))
import recheck as R
R.DATA=LATTICE/'certificate.py'
E=list(combinations(range(4),2))
D=[(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)];RE=[tuple((x-y)//2 for x,y in zip(D[i],D[j])) for i,j in E]
S0=R.SCALE
UW=[]          # integer (U*,W*) per certificate, U* as 3x3
for it in R.read_data()[0]:
    if type(it) is int: w=D[it] if it<4 else tuple(2*(k==it-4) for k in range(3));u=[[S0*a*b for b in w] for a in w];W=S0
    else:
        l,pl,(a,b,c,d,e,f)=it;u=[[a,f,e],[f,b,d],[e,d,c]];W=sum(l)+sum(t[-1] for t in pl)
    UW.append((u,W))
def G(p): return [[sum(x*r[i]*r[j] for x,r in zip(p,RE)) for j in range(3)] for i in range(3)]
def det(m): return m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1])-m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0])+m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0])
def adj(m): return [[m[(j+1)%3][(i+1)%3]*m[(j+2)%3][(i+2)%3]-m[(j+1)%3][(i+2)%3]*m[(j+2)%3][(i+1)%3] for j in range(3)] for i in range(3)]
# namings: 3x3 matrices P with P L = L, P d_i = s_i for a superbase s of the model lattice L
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def moves(s):
    for i in range(4):
        for j in range(4):
            if i!=j: yield [tuple(-x for x in s[k]) if k==i else s[k] if k==j else add(s[k],s[i]) for k in range(4)]
def key(s): return min(tuple(sorted(s)),tuple(sorted(tuple(-x for x in v) for v in s)))
bases=[D];seen={key(D)};front=[D]
for _ in range(2):
    nx=[]
    for s in front:
        for t in moves(s):
            if key(t) not in seen: seen.add(key(t));nx.append(t)
    bases+=nx;front=nx
DI=[[Q(x,1) for x in r] for r in adj([[D[j+1][i] for j in range(3)] for i in range(3)])];dd=det([[D[j+1][i] for j in range(3)] for i in range(3)])
PM=[]
for s in bases:
    assert all(sum(v[k] for v in s)==0 for k in range(3))
    for g in permutations(range(4)):
        C=[[s[g[j+1]][i] for j in range(3)] for i in range(3)]
        P=[[sum(C[i][k]*DI[k][j] for k in range(3))/dd for j in range(3)] for i in range(3)];assert abs(det(P))==1;PM.append(P)
PF=np.array([[[float(x) for x in r] for r in P] for P in PM]);UF=np.array([np.array(u,float)*S0/float(W)**2 for u,W in UW])
V=np.einsum('gij,njk,glk->gnil',PF,UF,PF).reshape(-1,3,3)     # P U P^T/W^2, index g*305+i
def row(M): return np.stack([M[...,0,0],M[...,1,1],M[...,2,2],2*M[...,1,2],2*M[...,0,2],2*M[...,0,1]],-1)
VR=row(V)
RR=np.array([[r[0]**2,r[1]**2,r[2]**2,r[1]*r[2],r[0]*r[2],r[0]*r[1]] for r in RE],float)   # p -> entries of G
NB=24*305                                                      # the first NB rows: namings of the given superbase only
ALLP=VR[:NB]@RR.T
def item(k):   # exact P U* P^T and W*
    P=PM[k//305];u,W=UW[k%305];return [[sum(P[a][s]*u[s][t]*P[b][t] for s in range(3) for t in range(3)) for b in range(3)] for a in range(3)],W
DIG=10**9
def sixth(q):  # largest multiple of 1e-9 whose sixth power is at most q
    n=int(q*DIG**6);x=int(float(q)**(1/6)*DIG)
    while x**6>n: x-=1
    while (x+1)**6<=n: x+=1
    return Q(x,DIG)
def dets(Pa): return np.linalg.det(np.einsum('ne,ei,ej->nij',Pa,np.array(RE,float),np.array(RE,float)))
def L_float(Pa,rows=ALLP): Pa=np.atleast_2d(Pa);return (27648*dets(Pa)/(Pa@rows.T).min(1)**3)**(1/6)
def L_bal(p,covfactor=16):
    """covfactor 16 belongs to det(B^T B)=1/16. Any other value is a deliberately wrong scaling."""
    g=G(p);gf=np.array([float(x) for x in (g[0][0],g[1][1],g[2][2],g[1][2],g[0][2],g[0][1])]);k=int((VR@gf).argmin())
    T,W=item(k);tr=sum(T[a][b]*g[a][b] for a in range(3) for b in range(3))
    return sixth(Q(1728*covfactor)*W**6*det(g)/(Q(S0)**3*tr**3)),k%305
def L_all(p):
    Ge=G(p);d=det(Ge);g=np.array([[float(x) for x in r] for r in Ge]);B=np.linalg.cholesky((16*float(d))**(-1/3)*g).T
    N=row(np.einsum('ij,njk,lk->nil',B,V,B)/4);sc=N[:,:3].sum(1).min();N/=sc       # 1/P^2 <= tr(N m), m>=0, tr m=1
    act=list(np.argsort(N[:,:3].sum(1))[:40]);cuts=np.empty((0,7))
    for _ in range(200):
        A=np.vstack([np.hstack([-N[act],np.ones((len(act),1))]),cuts])
        r=linprog([0]*6+[-1],A_ub=A,b_ub=np.zeros(len(A)),A_eq=[[1,1,1,0,0,0,0]],b_eq=[1],bounds=[(-1,1)]*6+[(None,None)],method='highs')
        assert r.status==0,r.message
        x=r.x;w,v=np.linalg.eigh(np.array([[x[0],x[5],x[4]],[x[5],x[1],x[3]],[x[4],x[3],x[2]]]));val=N@x[:6];new=[]
        if w[0]<-1e-9: cuts=np.vstack([cuts,np.append(-row(np.outer(v[:,0],v[:,0])),0)]);new=[0]
        bad=[int(k) for k in np.argsort(val)[:25] if val[k]<x[6]-1e-10 and k not in act]
        if not bad and not new: break
        act+=bad
    th=np.maximum(-r.ineqlin.marginals[:len(act)],0);th/=th.sum();use=[(act[j],int(round(th[j]*10**9))) for j in np.nonzero(th>1e-9)[0]];K=sum(c for _,c in use)
    U=[[Q(0)]*3 for _ in range(3)]
    for k,c in use:
        T,W=item(k);f=Q(c*S0,K*4*W*W)
        for a in range(3):
            for b in range(3): U[a][b]+=f*T[a][b]
    # P^{-2} <= largest eigenvalue of B U B^T. If rho G^{-1}-U is positive definite (exact test), then P^6 >= 16 det G/rho^3
    Ad=adj(Ge);lam=max(np.linalg.eigvals(np.array([[float(x) for x in r] for r in U])@g).real)
    for eps in (1e-12,1e-11,1e-10,1e-9,1e-8,1e-7):
        rho=Q(lam*(1+eps));M=[[rho*Ad[a][b]/d-U[a][b] for b in range(3)] for a in range(3)]
        if M[0][0]>0 and M[0][0]*M[1][1]-M[0][1]*M[1][0]>0 and det(M)>0: return sixth(16*d/rho**3),len(use)
    raise ValueError('not certified')
def vectors(p):
    K=np.zeros((4,4))
    for x,(i,j) in zip(p,E): K[i,j]=K[j,i]=-float(x)
    for i in range(4): K[i,i]=-K[i].sum()
    C=np.linalg.cholesky(K[1:,1:]);C/=np.linalg.det(C)**(1/3);return np.vstack([-C.sum(0),C])
def voronoi(p):
    """floating point: volume, perimeter and wall moment of the Voronoi cell at covolume one (14 candidate faces)."""
    a=vectors(p);vs=[sum(a[i] for i in S) for n in (1,2,3) for S in combinations(range(4),n)];vol=per=0.;Mo=np.zeros((3,3))
    for v in vs:
        n=v/np.linalg.norm(v);h=np.linalg.norm(v)/2;t=np.cross(n,np.eye(3)[abs(n).argmin()]);t/=np.linalg.norm(t);b=np.cross(n,t)
        poly=[h*n+50*(x*t+y*b) for x,y in ((1,1),(-1,1),(-1,-1),(1,-1))]
        for u in vs:
            if u is v or not poly: continue
            f=[x@u-u@u/2 for x in poly];new=[]
            for k in range(len(poly)):
                x,y,fx,fy=poly[k],poly[(k+1)%len(poly)],f[k],f[(k+1)%len(poly)]
                if fx<=0: new.append(x)
                if (fx<0<fy) or (fy<0<fx): new.append(x+(y-x)*fx/(fx-fy))
            poly=new
        if len(poly)>2:
            q=np.array(poly)-poly[0];ar=abs(np.cross(q[1:-1],q[2:]).sum(0)@n)/2;per+=ar;vol+=ar*h/3;Mo+=ar*np.outer(n,n)/2
    return vol,per,Mo
if __name__=='__main__':
    import time
    print('superbases',len(bases),'namings',len(PM),'tests',len(V));one=Q(1);z=Q(0)
    for n,p in {'bcc':[one]*6,'fcc':[one,z,one,one,z,one],'sc':[one,one,one,z,z,z]}.items():
        t=time.time();a=L_bal(p);b=L_all(p);v=voronoi(p);print(n,'L_bal',float(a[0]),'item',a[1],'L_all',float(b[0]),'tests used',b[1],'Voronoi vol %.12f P %.12f'%v[:2],'float, own superbase',L_float([float(x) for x in p]),'%.2f s'%(time.time()-t))
    print('control bcc, covolume scaled wrongly (det B^T B = 1 in place of 1/16):',float(L_bal([one]*6,256)[0]))
    rng=np.random.default_rng(1)
    for _ in range(5):
        p=[Q(int(x)) for x in rng.integers(1,100,6)];print([int(x) for x in p],float(L_bal(p)[0]),float(L_float([float(x) for x in p])[0]),float(L_all(p)[0]),voronoi(p)[:2])
