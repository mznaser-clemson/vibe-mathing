"""Arb checks of endpoint conditions, C5, and tested C2/C4/C6 radii."""
from math import comb
from collections import Counter
import sys

import numpy as np
from flint import arb, ctx

import end
from rigorous import q


def A(x):
    return arb(q(x))


def positive_matrix(M,indices):
    N=[[M[i,j] for j in indices] for i in indices]
    for j in range(len(N)):
        p=N[j][j]
        if not p>0:
            return False
        c=[N[j][i]/p for i in range(j+1,len(N))]
        for i in range(j+1,len(N)):
            for k in range(i,len(N)):
                N[i][k]-=c[i-j-1]*N[j][k]
    return True


def bern_product(a,b):
    n,m=len(a)-1,len(b)-1
    return [sum(comb(n,j)*comb(m,i-j)*a[j]*b[i-j] for j in range(max(0,i-m),min(n,i)+1))
            /comb(n+m,i) for i in range(n+m+1)]


def bern_nonnegative(values,depth=0):
    if all(x>=0 for x in values):
        return True
    if not values[0]>=0 or not values[-1]>=0 or depth==16:
        return False
    left,right=[values[0]],[values[-1]]
    while len(values)>1:
        values=[(x+y)/2 for x,y in zip(values,values[1:])]
        left.append(values[0])
        right.append(values[-1])
    return bern_nonnegative(left,depth+1) and bern_nonnegative(right[::-1],depth+1)


def wall_odd(data,src):
    ue=A(src["ui"][int(src["ie"])])
    total=0
    for name,prefix,first in [("ui","pi_",int(src["ie"])),("uo","po_",0)]:
        knots=list(map(A,src[name]))
        for i in range(first,len(knots)-1):
            a=[-c for c in data.splines[prefix+"a11"][1][i]]
            b=[-p-2*q for p,q in zip(data.splines[prefix+"a22"][1][i],
                                      data.splines[prefix+"b1"][1][i])]
            # These are exact zeros from D2. Using interval subtraction of
            # two correlated quantities would lose the exact zero.
            if name=="uo" and i==0:
                b[0]=arb(0)
            if i==len(knots)-2:
                b[-1]=arb(0)
            u0,u1=knots[i:i+2]
            v=[u0*u0-ue*ue,u0*u1-ue*ue,u1*u1-ue*ue]
            if name=="ui" and i==first:
                v[0]=arb(0)
            right=[x+y for x,y in zip(bern_product(a,[ue*ue]*3),bern_product(b,v))]
            if name=="uo" and i==0:
                right[0]=arb(0)
            if i==len(knots)-2:
                right[-1]=arb(0)
            assert bern_nonnegative(a), (name,i,"c2=1",a)
            assert bern_nonnegative(right), (name,i,"c2=min",right)
            total+=1
    print("END rigorous C5 all wall parameters, Bernstein cells",total,flush=True)


def find_root():
    lo=arb("3.83170597020751231561443588630816076656454527428780192876229898991883930951901147021411287475742312672447473309723985960770829")
    hi=arb("3.83170597020751231561443588630816076656454527428780192876229898991883930951901147021411287475742312672447473309723985960770830")
    assert lo.bessel_j(1)>0 and hi.bessel_j(1)<0
    # On (0,2] the alternating Bessel series gives J1(r)/(r/2) >= 1-r^2/8.
    # The following balls fill [2,3.8], and J1 is strictly decreasing on the
    # remaining interval through the root bracket.
    def cover(a,b,fn):
        if fn(a.union(b))>0:
            return
        assert b-a>arb("1e-8")
        m=(a+b)/2
        cover(a,m,fn)
        cover(m,b,fn)
    cover(arb(2),arb("3.8"),lambda r:r.bessel_j(1))
    cover(arb("3.8"),hi,lambda r:r.bessel_j(1)/r-r.bessel_j(0))
    return lo.union(hi)


def determine(u,src,k):
    inner=u < 1
    part="inner" if inner else "outer"
    grid=list(map(A,src["ui" if inner else "uo"]))
    gridg=list(map(A,src["ug" if inner else "uo"]))
    ix=sum(u>knot for knot in grid)-1
    gi=sum(u>knot for knot in gridg)-1
    return part,ix,gi


def wall_even_test(r, re, flux, G, dG):
    a00,a01,a11,a22,b0,b1=flux[:6]
    a=-a22
    b=a22-a11+2*b1
    c=-a00+G/r
    d=dG-2*G/r
    e=b0-a01+G
    cap=1-(re/r)**2
    if not all(x>0 for x in (a,a+b*cap,c,c+d*cap)):
        return "C6 diagonal"
    quadratic=b*d
    linear=b*c+a*d-e*e
    def det(x):
        return a*c+linear*x+quadratic*x*x
    if not (det(0)>0 and det(cap)>0):
        return "C6 determinant endpoint"
    # A concave quadratic has a minimum at an endpoint. A convex one can
    # only have an interior minimum when its derivative changes sign.
    if not (quadratic<=0 or linear>=0 or linear+2*quadratic*cap<=0):
        if not (quadratic>0 and 4*quadratic*a*c-linear**2>0):
            return "C6 determinant vertex"
    return None


def check(data, u, part, ix, gi, before_re):
    r=u*data.k
    f=data.fields(r,part,ix,before_re)
    s0,s1,s2,s3=f[0]
    if not (s0>0 and s0*s2-s1*s1>0 and s3>0):
        return "C2"
    for sector in ("even","odd"):
        M=end.matrix(r,f,sector,scalar="arb")
        for n,ids in [(7,end.EVEN),(5,end.ODD)]:
            if n==7 and part=="inner" and sector=="even":
                t,w=f[-2:]
                kernel=[t,-1,w,-1/r,w*t,-w,0]
                # Any nonzero component can remove the exact kernel. Choosing
                # its largest component avoids an ill-conditioned complement.
                j=max(range(n),key=lambda j:float(arb(kernel[j]).mid().__abs__()))
                if arb(kernel[j]).contains(0):
                    j=1
                ids=[i for k,i in enumerate(ids) if k!=j]
            if not positive_matrix(M,ids):
                return f"C4 {part} {sector} {n}"
    if before_re:
        return None
    G,dG=data.spl("GI" if part=="inner" else "GO",r,gi)
    return wall_even_test(r,data.re,f[3],G,dG)


def disk_right(data,u):
    # Divide the Taylor expansions symbolically before evaluation. All
    # real derivatives of J1 have abs <= 1 by the integer-order integral.
    r=u*data.k
    x=(u-1)*data.k
    J1dd=-data.J/data.k
    J1ddd=(3/data.k**2-1)*data.J
    L=data.J+J1dd*x/2+J1ddd*x*x/6+arb(0,(abs(x)**3/24).upper())
    M=-data.J/2-J1dd*x/6-J1ddd*x*x/24+arb(0,(abs(x)**3/120).upper())
    if L.contains(0):
        raise ArithmeticError("could not bound the divided Bessel function")
    ratio=M/L
    j0=data.J+x*x*M
    return x*ratio, x/r-j0/L, ratio


def norm_origin(data,r,ix):
    # L=2*J1/r, D0=(J0-1)/r^2, D1=(L-1)/r^2. Evaluate their alternating
    # series with tail bounded by the first omitted absolute term.
    a,b=arb(-1)/4,arb(-1)/8
    d0,d1=a,b
    r2=r*r
    for j in range(2,18):
        a=-a*r2/(4*j*j)
        b=-b*r2/(4*j*(j+1))
        d0+=a
        d1+=b
    a=-a*r2/(4*18*18)
    b=-b*r2/(4*18*19)
    d0+=arb(0,abs(a).upper())
    d1+=arb(0,abs(b).upper())
    T=data.T
    L=1+r2*d1
    dq=(d0/(1-data.J)-d1)/L
    f=1+r2*dq
    e=data.re-r
    i0=data.spl("i_s0",r,ix)[0]
    i1=data.spl("i_s1",r,ix)[0]
    i3=data.spl("i_s3",r,ix)[0]
    s0=1/T**2+r2*i0
    s1=r*e*e*i1
    s2=-(2*dq+r2*dq*dq)+2*T*f*e*e*i1-T*T*f*f*i0
    s3=s2+e*e*i3
    return s0,s1,s2,s3


def c2_c6(data,src):
    ctx.prec=180
    ue=A(src["ui"][int(src["ie"])])
    origin=arb(1)/16
    right=1-arb(1)/128
    outer_end=A(src["uo"][-1])
    knots=sorted(set(map(float,np.r_[src["ui"],src["uo"],src["ug"],float(origin),float(right)])))
    count=0
    for left,upper in zip(knots,knots[1:]):
        lo,hi=A(left),A(upper)
        mid=(lo+hi)/2
        part,ix,gi=determine(mid,src,data.k)
        queue=[(lo,hi,0)]
        while queue:
            lo,hi,depth=queue.pop()
            u=lo.union(hi)
            r=u*data.k
            inner=part=="inner"
            def spl(name):
                return data.spl(name,r,ix)
            status=None
            if inner and mid<origin:
                S=norm_origin(data,r,ix)
            elif inner:
                if mid>=right:
                    try:
                        t,_,_=disk_right(data,u)
                    except ArithmeticError:
                        t=None
                else:
                    t=(r.bessel_j(0)-data.J)/r.bessel_j(1)
                if t is not None:
                    e=data.re-r if mid<ue else arb(0)
                    T=data.T
                    s0=r**4*spl("i_s0")[0]+r*r/T**2
                    s1=r**3*e**2*spl("i_s1")[0]
                    s2=1+2*t*s1-t*t*s0
                    S=(s0,s1,s2,s2+r*r*e*e*spl("i_s3")[0])
                else:
                    status="divided Bessel"
            else:
                s0=spl("o_s0")[0]
                s2=spl("o_s2")[0]
                S=(s0,arb(0),s2,s2)
            if status is None:
                s0,s1,s2,s3=S
                if not (s0>0 and s0*s2-s1*s1>0 and s3>0):
                    status="C2"
            if status is None and mid>=ue:
                if inner:
                    try:
                        if mid<right:
                            j0,j1=r.bessel_j(0),r.bessel_j(1)
                            t=(j0-data.J)/j1
                            w=1/r-j0/j1
                            wt=w*t
                            xw=(r-data.k)*w
                        else:
                            t,xw,tr=disk_right(data,u)
                            wt=xw*tr
                    except ArithmeticError:
                        status="divided Bessel"
                    else:
                        om,omd=spl("i_om")
                        derivative=-om+(data.k-r)*omd
                        a00=r*spl("i_a00")[0]
                        a22=r*spl("i_a22")[0]
                        b0=spl("i_b0")[0]
                        a01=t*a00+wt*s0
                        a11=2*t*a01-t*t*a00-(data.k-r)*om/r
                        b1=-xw*om-1/r+t*b0-derivative/2
                        flux=(a00,a01,a11,a22,b0,b1)
                        G,dG=data.spl("GI",r,gi)
                elif ix==len(src["uo"])-2:
                    start=A(src["uo"][-2])
                    H=(outer_end-start)*data.k
                    t=(u-start)/(outer_end-start)
                    a=1-t
                    def div_end(c):
                        return c[0]*a*a+3*c[1]*t*a+3*c[2]*t*t
                    F={tag:data.splines["o_"+tag][1][ix] for tag in ("a00","a11","a22","a01","b0","b1")}
                    bdiff=[v-w for v,w in zip(F["b0"],F["a01"])]
                    flux=(div_end(F["a00"]),arb(0),
                          div_end(F["a11"]),div_end(F["a22"]),div_end(bdiff),div_end(F["b1"]))
                    g=data.splines["GO"][1][gi]
                    G=g[0]*a*a+3*g[1]*t*a
                    dG=3*((g[1]-g[0])*a-2*g[1]*t)/H
                else:
                    flux=tuple(spl("o_"+tag)[0] for tag in ("a00","a01","a11","a22","b0","b1"))
                    G,dG=data.spl("GO",r,gi)
                if status is None:
                    status=wall_even_test(r,data.re,flux,G,dG)
            if status is None:
                count+=1
            else:
                assert depth<19,(status,float(lo.mid()),float(hi.mid()))
                midpoint=(lo+hi)/2
                queue.extend([(lo,midpoint,depth+1),(midpoint,hi,depth+1)])
    assert data.tau>0 and data.Kinf>0
    print("END C2 and C6 rigorous interval coverage",count,"boxes plus exact far field",flush=True)


def compact_intervals(data,src):
    cuts=[arb(1)/32,1-arb(1)/32,1+arb(1)/32,A(src["uo"][-1])-arb(1)/32]
    knots=np.unique(np.r_[src["ui"],src["uo"],src["ug"]])
    ue=A(src["ui"][int(src["ie"])])
    accepted=0
    uncertain=Counter()
    example={}
    total=0
    for left,right in zip(knots,knots[1:]):
        for start,stop in zip(cuts[::2],cuts[1::2]):
            a,b=max(start,A(left)),min(stop,A(right))
            if a>=b:
                continue
            mid=(a+b)/2
            part,ix,gi=determine(mid,src,data.k)
            queue=[(a,b,0)]
            while queue:
                a,b,depth=queue.pop()
                total+=1
                failure=check(data,a.union(b),part,ix,gi,mid<ue)
                if failure is None:
                    accepted+=1
                elif depth<15:
                    m=(a+b)/2
                    queue.extend([(a,m,depth+1),(m,b,depth+1)])
                else:
                    uncertain[failure]+=1
                    example.setdefault(failure,(float(a.mid()),float(b.mid())))
    print("END compact interval boxes",accepted,"tried",total,
          "uncertain",dict(uncertain),"first boxes",example,flush=True)
    assert not uncertain


def run():
    ctx.prec=440
    k=find_root()
    J=k.bessel_j(0)
    with np.load("certificate-069/END_eps0.8.npz") as src:
        data=end.Data(A,k,J)
        assert all(abs(x)<arb("1e-14") for x in data.changes)
        wall_odd(data,src)
        if "--scalar" in sys.argv:
            c2_c6(data,src)
            return
        if "--interval" in sys.argv:
            ctx.prec=180
            compact_intervals(data,src)
            return
        knots=np.unique(np.r_[src["ui"],src["uo"],src["ug"]])
        ue=A(src["ui"][int(src["ie"])])
        n=0
        uncertain=[]
        for left,right in zip(knots,knots[1:]):
            a,b=A(left),A(right)
            part,ix,gi=determine((a+b)/2,src,k)
            near=[arb(10)**-n for n in (4,7,10,15,20)]
            pts=[arb(j)/401 for j in range(1,401)]+near+[1-p for p in near]
            for t in pts:
                u=a+(b-a)*t
                failure=check(data,u,part,ix,gi,u<ue)
                n+=1
                if failure:
                    uncertain.append((str(u),failure))
        print("END Arb sample radii",n,"uncertain",len(uncertain),uncertain[:8],flush=True)
        assert not uncertain


if __name__=="__main__":
    run()
