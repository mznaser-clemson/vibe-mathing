"""Exact Bernstein/LDL checker for slab 1 and rational far-field checks."""
from functools import lru_cache
from math import comb
from pathlib import Path
import sys

from flint import arb, ctx, fmpq, fmpq_mat, fmpz
import numpy as np

import end
from slabs import Slab, lifted, optim, X, K


def q(x):
    if isinstance(x,fmpq):
        return x
    return fmpq(*float(x).as_integer_ratio())


def exact_basis(knots, nodes, middle):
    span=next(i for i in range(len(knots)-1) if knots[i]<=middle<knots[i+1])
    ids=range(span-3,span+1)
    val,der=[],[]
    for r in nodes:
        memo={}
        def N(i,p):
            key=i,p
            if key not in memo:
                if p==0:
                    memo[key]=fmpq(int(i==span))
                else:
                    di=knots[i+p]-knots[i]
                    dj=knots[i+p+1]-knots[i+1]
                    memo[key]=((r-knots[i])*N(i,p-1)/di if di else fmpq(0))+(
                        (knots[i+p+1]-r)*N(i+1,p-1)/dj if dj else fmpq(0))
            return memo[key]
        def derivative(i):
            di=knots[i+3]-knots[i]
            dj=knots[i+4]-knots[i+1]
            return (3*N(i,2)/di if di else fmpq(0))-(3*N(i+1,2)/dj if dj else fmpq(0))
        val.append([N(i,3) for i in ids])
        der.append([derivative(i) for i in ids])
    return ids,fmpq_mat(val),fmpq_mat(der)


@lru_cache
def transform(n):
    pts=[fmpq(i,n) for i in range(n+1)]
    B=fmpq_mat([[comb(n,j)*t**j*(1-t)**(n-j) for j in range(n+1)] for t in pts])
    return pts,B.inv()


def grid(knots,lo,hi,n):
    ts,B=transform(n)
    nodes=[lo+(hi-lo)*t for t in ts]
    ix,V,D=exact_basis(knots,nodes,(lo+hi)/2)
    return np.array(nodes,dtype=object), ix,V,D,B


class ExactSlab:
    def __init__(self,slab):
        self.z,self.t=[[q(x) for x in ks] for ks in slab.knots]
        self.wall=[q(x) for x in slab.data["k0"]]
        self.rho=[q(x) for x in slab.data["rho"]]
        self.C=np.vectorize(q,otypes=[object])(slab.C)
        self.dm,self.dp=q(slab.dm),q(slab.dp)

    def fields(self,box,n,m,wall=False):
        x0,x1,y0,y1=box
        xs,xi,X,Xd,I=grid(self.z,x0,x1,n)
        ys,yi,Y,Yd,J=grid(self.t,y0,y1,m)
        f=np.empty((n+1,m+1,19),dtype=object)
        dx,dy=np.empty_like(f),np.empty_like(f)
        for l,C in enumerate(self.C):
            M=fmpq_mat(C[np.ix_(xi,yi)].tolist())
            YM=M*Y.transpose()
            for target,F in [(f,X*YM),(dx,Xd*YM),(dy,(X*M)*Yd.transpose())]:
                target[:,:,l] = np.array(F.tolist(),dtype=object)
        far_shape=(-1,19)
        x=np.repeat(xs,m+1)
        y=np.tile(ys,n+1)
        if wall:
            ri,R,Rd=exact_basis(self.wall,list(ys),(y0+y1)/2)
            c=fmpq_mat([[self.rho[i]] for i in ri])
            r0=np.array([v[0] for v in (R*c).tolist()],dtype=object)
            r1=np.array([v[0] for v in (Rd*c).tolist()],dtype=object)
            a00,_,a02,a11,_,a22=f[:,:,6:12].transpose(2,0,1)
            return np.stack((a11,a22,a02+r0[None,:],a00+r1[None,:]),axis=-1),I,J
        return x,y,tuple(a.reshape(far_shape) for a in (f,dx,dy)),I,J

    def controls(self,box,wall=False):
        if wall:
            f,I,J=self.fields(box,3,3,True)
            return to_bernstein(f,I,J)
        x0,x1,y0,y1=box
        kappa=fmpq(73,4)
        lo=min(x0*x0,x1*x1) if x0*x1>0 else fmpq(0)
        lo+=y0*y0
        hi=max(x0*x0,x1*x1)+y1*y1
        outputs=[]
        for branch in ("in","out"):
            if (branch=="in" and lo>=kappa) or (branch=="out" and hi<=kappa):
                continue
            n,m=(10,9) if branch=="in" else (6,5)
            x,y,fields,I,J=self.fields(box,n,m)
            if branch=="out":
                lower=max(lo,kappa)
                V=(lower+hi-x*x-y*y)/(lower*hi)
            else:
                V=fmpq(0)
            dims=(n+1,m+1,12,12)
            a=np.array([max(self.dm,-z) for z in x],dtype=object)
            b=np.full_like(a,self.dp)
            for d in (a,b):
                F=lifted(x,y,d,fields,branch,V).reshape(dims)
                outputs.append(to_bernstein(F,I,J).reshape(-1,12,12))
        return np.concatenate(outputs,axis=0)


def to_bernstein(F,I,J):
    n,m,*ss=F.shape
    size=int(np.prod(ss))
    A=I*fmpq_mat(np.vectorize(q,otypes=[object])(F.reshape(n,m*size)).tolist())
    # Apply the other one-dimensional change of basis to all right-hand sides.
    temp=np.array(A.tolist(),dtype=object).reshape(n,m,size).transpose(1,0,2)
    B=J*fmpq_mat(temp.reshape(m,n*size).tolist())
    return np.array(B.tolist(),dtype=object).reshape(m,n,*ss).swapaxes(0,1)


def as_float(M):
    return np.vectorize(lambda x:int(x.numerator)/int(x.denominator),otypes=[float])(M)


def pd_integer(A):
    size=len(A)
    previous=fmpz(1)
    for j in range(size):
        p=A[j][j]
        if p<=0:
            return False
        for i in range(j+1,size):
            for k in range(i,size):
                A[i][k]=(A[i][k]*p-A[j][i]*A[j][k])//previous
        previous=p
    return True


def verify_matrices(M,mu,diagonal=16):
    # Round F to the nearest 2^-40. Round each multiplier to 2^-39 so that
    # its half-entry in F + mu.K is exactly an integer in these units.
    mid=[[(i,j,int(round(mul*2))) for i,j in zip(*np.nonzero(np.triu(mulmat)))
          for mul in [mulmat[i,j]]] for mulmat in K]
    floor=2**40
    for F, coeff in zip(M,mu):
        A=[[fmpz(0) if j<i else (q(F[i,j])*floor+fmpq(1,2)).floor()
            for j in range(12)] for i in range(12)]
        for i in range(12):
            A[i][i] -= diagonal
        for positions,c in zip(mid,coeff):
            val=round(float(c)*2**39)
            for i,j,sign in positions:
                A[i][j]+=sign*val
        if not pd_integer(A):
            return False
    return True


def split(box):
    x0,x1,y0,y1=box
    xm,ym=(x0+x1)/2,(y0+y1)/2
    return [(a,b,c,d) for a,b in ((x0,xm),(xm,x1)) for c,d in ((y0,ym),(ym,y1))]


def slab_exact(slab, only_wall=False):
    e=ExactSlab(slab)
    xs=sorted(set([q(x) for x in slab.b1]+[-e.dm]))
    ys=[q(x) for x in slab.b2]
    boxes=[(a,b,c,d) for a,b in zip(xs,xs[1:]) for c,d in zip(ys,ys[1:])]
    walls=[box for box in boxes if box[1]<=-e.dm]
    areas=[]
    jobs=[("wall",walls)] if only_wall else [("wall",walls),("matrix",boxes)]
    for label,queue in jobs:
        count,certs,area=0,0,fmpq(0)
        todo=[(box,0) for box in queue]
        while todo:
            box,depth=todo.pop()
            v=e.controls(box,label=="wall")
            if label=="wall":
                ok=all(a>0 and b>0 and b*d>c*c for a,b,c,d in v.reshape(-1,4))
                n=v.size//4
            else:
                fv=as_float(v)
                means,mu=optim(fv,margin=5e-8,steps=32)
                ok=means.min()>=4e-10 and verify_matrices(v,mu)
                n=len(means)
            if ok:
                a,b,c,d=box
                area+=(b-a)*(d-c)
                count+=1
                certs+=n
                if count%20==0 and not only_wall:
                    print(label,count,certs,"pending",len(todo),flush=True)
            else:
                assert depth<8, (label,box,float(means.min()) if label=="matrix" else "wall")
                todo.extend((child,depth+1) for child in split(box))
        areas.append(area)
        print("rigorous slab",label,count,certs,"area",area,flush=True)
    expected=[(e.dp-e.dm)*q(X),(q(X)+e.dp)*q(X)]
    assert areas==expected[:len(jobs)]


def far_slab(slab):
    f=np.array([[q(x) for x in slab.edge]],dtype=object)
    z=np.array([q(0)],dtype=object)
    M=lifted(z,z,z,(f,f*0,f*0),"out",fmpq(4,73))
    val,mul=optim(as_float(M),margin=0.166,steps=200)
    assert verify_matrices(M,mul,diagonal=(fmpq(83,500)*2**40).ceil()+7)
    print("slab far exact PSD margin > 0.166, numerical witness",val[0],flush=True)


def far_end():
    ctx.prec=180
    lo=arb("3.8317059702075123156144358863081607665645452742878")
    hi=arb("3.8317059702075123156144358863081607665645452742880")
    assert lo.bessel_j(1)>0 and hi.bessel_j(1)<0
    root=lo.union(hi)
    J=root.bessel_j(0)
    data=end.Data(lambda x:arb(q(x)),root,J)
    assert data.R>arb("6.99") and data.re<arb(25)/8
    T=data.T
    limits=[1/T**2,2*T*data.re**2*data.at("i_s1",False)
                     -T**2*data.at("i_s0",False)-2*(T/8-arb(1)/2)/T]
    limits.append(limits[1]+data.re**2*data.at("i_s3",False))
    assert all(x>0 for x in limits)
    print("END rigorous C2 origin limits (s0,s2,s3)",*[str(x) for x in limits],flush=True)
    # The far matrix is evaluated at a conservative lower radius, with all
    # its entries exact binary rationals, including the uncorrected terminal multipliers.
    with np.load("certificate-069/END_eps0.8.npz") as z:
        r=fmpq(699,100)
        s0,s2,c1e,c1o,ome,omo=[q(z[name]) for name in ("tau","Kinf","c1e","c1o","ome","omo")]
        half=fmpq(1,2)
        mult=tuple(q(z["O"][np.flatnonzero(z["O_names"]==("o_"+n))[0],-1,3])
                   for n in ("o1","o2","o3","n2","n3"))
    o=fmpq(0)
    fields=((s0,o,s2,s2),(o,)*4,mult,
            (o,c1e*half,o,o,c1e*half,o,ome,o,o,o,o,o),
            (o,c1o*half,o,o,c1o*half,o,omo,o,o,o,o,o),None,None)
    for sector in ("even","odd"):
        M=end.matrix(r,fields,sector,scalar="rational").reshape(1,12,12)
        assert verify_matrices(M,np.zeros((1,9)))
    print("END both far matrices exact PD at r=6.99, hence all r>=R0",flush=True)


if __name__=="__main__":
    path=next(Path("certificate-069/slabs").glob("s_0.0000_*.npz"))
    slab=Slab(path)
    slab.exact_structure()
    if "--walls-only" in sys.argv:
        for p in sorted(path.parent.glob("*.npz")):
            print(p.name,end=" ",flush=True)
            slab_exact(Slab(p),only_wall=True)
    else:
        far_slab(slab)
        far_end()
    if "--far-only" not in sys.argv and "--walls-only" not in sys.argv:
        slab_exact(slab)
