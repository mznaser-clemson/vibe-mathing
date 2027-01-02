"""Rebuild proof.md B1-B4, and check the supplied slab files."""
import hashlib
from itertools import combinations
from pathlib import Path
import re
import sys

import numpy as np
from scipy.interpolate import BSpline
from scipy.optimize import minimize


TRI = [(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)]
Y = np.eye(6,dtype=int)[3:]
L1 = np.eye(6,dtype=int)[[4,0,1]]
L2 = np.eye(6,dtype=int)[[5,1,2]]
K = np.zeros((9,12,12))
for l, (u,v,i,j) in enumerate(
        (u,v,i,j) for u,v in combinations((3,6,9),2) for i,j in combinations(range(3),2)):
    K[l,u+i,v+j] = K[l,v+j,u+i] = 0.5
    K[l,u+j,v+i] = K[l,v+i,u+j] = -0.5
KF = K.reshape(9,144)
IDENTITY = np.eye(12)
FAR=np.array([77,35,82,-60,1])/64
X=37/8
KAPPA=73/4


def clamped(knots):
    return np.r_[[knots[0]]*3,knots,[knots[-1]]*3]


def lifted(z1,z2,d,arrays,branch=None,potential=None):
    """The quadratic form (2), polarized in [m,y,a,b]."""
    v,dx,dy = arrays
    N=len(v)
    S, Sx, Sy = (np.zeros((N,3,3),dtype=v.dtype) for _ in range(3))
    A1,A2,A1x,A2y = (np.zeros_like(S) for _ in range(4))
    for l,(i,j) in enumerate(TRI):
        scale = z1+d if l in (1,4) else 1
        S[:,i,j] = S[:,j,i] = scale*v[:,l]
        Sx[:,i,j] = Sx[:,j,i] = scale*dx[:,l] + (v[:,l] if l in (1,4) else 0)
        Sy[:,i,j] = Sy[:,j,i] = scale*dy[:,l]
        for M,index,T in [(A1,6+l,v),(A2,12+l,v),(A1x,6+l,dx),(A2y,12+l,dy)]:
            M[:,i,j] = M[:,j,i] = T[:,index]

    F=np.zeros((N,12,12),dtype=v.dtype)
    G=F[:,:6,:6]
    G[:,0,0]=G[:,2,2]=1
    G[:,0,2]=G[:,2,0]=1+v[:,18]
    G[:,1,1]=-2*v[:,18]
    G[:,4,4]=G[:,5,5]=-1
    G += Y.T@(A1x+A2y)@Y
    D=Y.T@(A1@L1+A2@L2)
    G += D+D.transpose(0,2,1)
    for i,j,value in [(4,2,dx[:,18]),(5,1,-dx[:,18]),(4,1,-dy[:,18]),(5,0,dy[:,18])]:
        G[:,i,j] += value/2
        G[:,j,i] += value/2

    r2=z1*z1+z2*z2
    kappa=KAPPA if v.dtype!=object else type(v.flat[0])(73,4)
    ii=(r2<=kappa) if branch is None else np.broadcast_to(branch=="in",(N,))
    Q=(3-3*r2/kappa+(r2/kappa)**2)/kappa
    dh=3*(1-r2/kappa)**2/kappa
    V=1/np.where(ii,1,r2) if potential is None else potential
    potential_coeff=np.where(ii,Q*(r2-1),1-V)
    F[:,3:6,3:6] += potential_coeff[:,None,None]*S
    weight=np.where(ii,4*Q,1)
    F[:,6:9,6:9]=F[:,9:12,9:12]=weight[:,None,None]*S
    X1=Sx@Y+2*S@L1
    X2=Sy@Y+2*S@L2
    for block, P, U, Z in [(slice(6,9),X1,z1,z2),(slice(9,12),X2,-z2,z1)]:
        cross=(2*Q)[:,None,None]*(U[:,None,None]*X1+Z[:,None,None]*X2)
        if block.start==6:
            cross += (4*dh)[:,None,None]*(S@Y)
        cross=np.where(ii[:,None,None],cross,P)/2
        F[:,block,:6]=cross
        F[:,:6,block]=cross.transpose(0,2,1)
    return F


class Slab:
    def __init__(self, path):
        self.path=path
        with np.load(path) as data:
            self.data={name:data[name] for name in data.files}
        d=self.data
        self.dm,self.dp,self.b1,self.b2 = (d[key] for key in ("dm","dp","b1","b2"))
        self.C=d["C"]
        self.knots=[d["k1"],d["k2"]]
        self.rho=BSpline(d["k0"],d["rho"],3)
        self.bases=[BSpline(k,np.eye(len(k)-4),3) for k in self.knots]
        tau,Kinf,c1,om,cw=FAR
        self.edge=np.array([tau,0,0,Kinf,0,Kinf,
                            cw,c1/2,0,cw,0,cw,0,0,c1/2,0,0,0,om])

    def exact_structure(self):
        d=self.data
        signs=[(-1)**((i==2)+(j==2)) for i,j in TRI]
        parity=np.array(signs+signs+[-s for s in signs]+[1])
        assert np.array_equal(self.C,parity[:,None,None]*self.C[:,:,::-1]), "parity"
        for arr in (self.C[:,-1,:],self.C[:,:,-1],self.C[:,:,0]):
            assert np.all(arr==self.edge[:,None]), "edges"
        assert self.b1[0]==-self.dp and self.b2[0]==0 and self.b1[-1]==self.b2[-1]==X
        assert np.all(np.diff(self.b1)>0) and np.all(np.diff(self.b2)>0)
        assert np.array_equal(d["k0"],clamped(self.b2))
        assert np.array_equal(d["k1"],clamped(self.b1))
        assert np.array_equal(d["k2"],clamped(np.r_[-self.b2[:0:-1],self.b2]))
        for a in [self.C,d["rho"]]:
            dyadic=np.ldexp(a,30)
            assert np.all(dyadic==np.rint(dyadic)) and abs(dyadic).max()<2**53
        assert d["rho"][-1]==0 and self.rho(X)==0
        assert np.array_equal(d["far"],FAR) and d["KA2"]==KAPPA
        assert np.array_equal(d["PH"],[1,-1]) and d["B0"]==2 and X*X>KAPPA
        digest=hashlib.sha256(self.path.read_bytes()).hexdigest()
        assert re.search(re.escape(self.path.name)+r"` \| `"+digest,PROOF)

    def fields(self,x,y):
        u,v=self.bases
        xx,yy=u(x),v(y)
        def ev(P,Q):
            return np.einsum("ni,lij,nj->nl",P,self.C,Q,optimize=True)
        return ev(xx,yy), ev(u(x,nu=1),yy), ev(xx,v(y,nu=1))

    def wall(self,x,t,values=None):
        if values is None:
            values=self.fields(x,t)[0]
        a00,_,a02,a11,_,a22=values[:,6:12].T
        b=a02+self.rho(t)
        c=a00+self.rho(t,nu=1)
        low=(a22+c-np.hypot(a22-c,2*b))/2
        return a11,low


def optim(F, margin=1e-6, steps=45):
    # K_l have unit Frobenius norm and disjoint supports. Orthogonal projections
    # alternate between the affine space and a cone with a strictly positive floor.
    F=F.copy()
    best=np.linalg.eigvalsh(F)[:,0]
    multipliers=np.zeros((len(F),9))
    active=np.flatnonzero(best<margin)
    base=F.copy()
    coeff=np.zeros((len(F),9))
    for _ in range(steps):
        if len(active)==0:
            break
        ev,U=np.linalg.eigh(F[active])
        take=ev[:,0]>best[active]
        upd=active[take]
        best[upd]=ev[take,0]
        multipliers[upd]=coeff[upd]
        keep=ev[:,0]<margin
        active=active[keep]
        if len(active)==0:
            break
        U=U[keep]
        correction=(U*np.maximum(margin*2-ev[keep],0)[:,None,:])@U.transpose(0,2,1)
        coeff[active] += 1.7*(correction.reshape(len(active),144)@KF.T)
        F[active] = base[active]+(coeff[active]@KF).reshape(len(active),12,12)
    for i in np.flatnonzero(best<margin):
        def objective(mu):
            vals,vecs=np.linalg.eigh(base[i]+(mu@KF).reshape(12,12))
            gap=vals-vals[0]
            temperature=2e-6
            weights=np.exp(-gap/temperature)
            value=-vals[0]+temperature*np.log(weights.sum())
            W=(vecs*(weights/weights.sum()))@vecs.T
            return value,-(KF@W.ravel())
        res=minimize(objective,multipliers[i],method="L-BFGS-B",jac=True,
                     options={"maxiter":180,"gtol":1e-9,"ftol":1e-13})
        b=np.linalg.eigvalsh(base[i]+(res.x@KF).reshape(12,12))[0]
        if b>best[i]:
            best[i]=b
            multipliers[i]=res.x
    return best,multipliers


def grid(b,n):
    return np.unique(np.concatenate([np.linspace(x,y,n+1) for x,y in zip(b,b[1:])]))


def sample(slab,n):
    u=grid(np.unique(np.r_[slab.b1,-slab.dm]),n)
    v=grid(slab.b2,n)
    xx,yy=np.meshgrid(u,v,indexing="ij")
    x,y=xx.ravel(),yy.ravel()
    f=slab.fields(x,y)
    count=0
    low=(np.inf,)
    nfail=0
    for d in (np.maximum(slab.dm,-x),np.full_like(x,slab.dp)):
        F=lifted(x,y,d,f)
        q,mu=optim(F)
        i=int(np.argmin(q))
        if q[i]<low[0]:
            low=(q[i],x[i],y[i],d[i])
        count+=len(q)
        nfail+=int(np.sum(q<2**-37))
    select=x<=-slab.dm
    w=slab.wall(x[select],y[select],f[0][select,:])
    wall_min=[(float(a[i]),float(x[select][i]),float(y[select][i])) for a in w for i in [int(np.argmin(a))]]
    return count,tuple(map(float,low)),nfail,wall_min


PROOF=Path("proof.md").read_text(encoding="utf-8")


if __name__=="__main__":
    paths=sorted(Path("certificate-069/slabs").glob("*.npz"))
    slabs=[Slab(path) for path in paths]
    assert len(slabs)==12 and slabs[0].dm==0 and slabs[-1].dp==25/8
    assert all(a.dp==b.dm and a.dm<a.dp for a,b in zip(slabs,slabs[1:]))
    for slab in slabs:
        slab.exact_structure()
    print("slabs exact structure and hashes OK",len(slabs),flush=True)
    for slab in slabs:
        print(slab.path.name,sample(slab,int(sys.argv[1]) if len(sys.argv)>1 else 6),flush=True)
    s=slabs[0]
    arr=(s.edge[None,:],np.zeros((1,19)),np.zeros((1,19)))
    M=lifted(np.array([X]),np.array([0.]),np.array([0.]),arr,"out",1/KAPPA)
    print("far reference slab matrix",optim(M,margin=0.15,steps=90)[0][0])
