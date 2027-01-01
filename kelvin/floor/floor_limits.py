"""Two certified statements on the limits of the method for the weights of Section S4.3. They are not used in the proof of Theorem 3.

    python -B floor_limits.py                   proves  V <= 5.1017,  price at the midpoint of a face of the unit cube > 0.98724,
                                                and V/price < 5.17; must end with VERIFIED and exit code 0
    python -B floor_limits.py --vmax 5.1011     must end with REJECTED and exit code 1 (the true V is larger)
    python -B floor_limits.py --price 0.9876    must end with REJECTED and exit code 1
    options --only volume|price, --nz --nx --ns (cells for z, for each of the two other coordinates, time slices per panel), --data FILE

Input 035-pair.txt. The setup, the exact conditions and the integral for V are imported from floor_flat.py in the same folder.

Volume. On r <= 1.92 the two-sided enclosure of floor_flat.py with the small masses kept. For r > 1.92 the mass q is below the first
positive knot, so H_t(q) = H_t'(0) q >= 0 by (C3), and the integral of q over |x| > 1.92 is P(|Y+wZ| > 1.92) with Y uniform in the ball of
radius R, at most P(|Z| > a) = 2(Phi(-a)+a phi(a)) with a = (1.92-R)/w.

Price. Cells [-1,0]x[-1/2,1/2]^2 and [0,1]x[-1/2,1/2]^2, y = 0. By symmetry take z >= 0. With A = 1/w, the masses are a_i c(x1) c(x2) and
a_k c(x1) c(x2) with a_i = Phi(A-z)-Phi(-z), a_k = Phi(A+z)-Phi(z), c(x) = Phi(A/2-x)-Phi(-A/2-x), and z, x1, x2 are independent standard
normal. a_i, a_k, c increase with A; c falls in |x|; a_k falls in z; a_i rises in z up to A/2 and then falls. For s = d z,
    f(s) - sqrt(1-l^2) - s l,   f(s) = sqrt(1+s^2),   l = X(v_i)-X(v_k),
is >= 0 and convex in l and in s separately, so its maximum over a box is attained at a corner. With the term in eps the price can be lower
by at most b eps z (X(v_i)-X(c_*))_+. The mean of this loss is bounded above over boxes and subtracted from E f(dZ). For |z|, |x1| or
|x2| > 6 the loss is at most 1+3s <= 2+2|z|. Node 2 costs at least sqrt(1-10^-8) - 10^-4 b tau_2 E|Z| by (C2)."""
import sys,argparse,time
import floor_flat as f
from floor_flat import A,F,arb,Phi,phi,need,TIMES,RAD,CAP,X2MAX,CLAMP,PI,EPS
from bisect import bisect_right
def volume(s,nr,nt):
    V=f.numerator(s,nr,nt,True);a=(A('1.92')-RAD)*A(TIMES[0]).exp()
    slope=max(y[0] for p in s.H for y in p)                 # H_t'(0) is affine in t on each panel
    return V+arb(0).union(A((TIMES[-1]-TIMES[0])*slope)*2*(Phi(-a)+a*phi(a)))
class Node:
    """range of X_j on an interval of masses"""
    def __init__(s,S,j):
        s.v=[float(x) for x in S.v];s.va=[A(x) for x in S.v];X=S.X[j];s.y=[A(x) for x in X]
        s.k=[A((q-p)/(y-x)) for p,q,x,y in zip(X,X[1:],S.v,S.v[1:])];s.last=len(X)-2;s.cap=A(CAP)
        s.top=A(X[CLAMP])
    def at(s,i,x):return s.y[i]+s.k[i]*(x-s.va[i])
    def range(s,lo,hi):
        need(lo>=0 and hi<=s.cap,'mass range')
        i=max(0,min(s.last,bisect_right(s.v,float(lo)-1e-14)-1));k=max(0,min(s.last,bisect_right(s.v,float(hi)+1e-14)-1))
        a,b=s.at(i,lo),s.at(k,hi);l,h=a.lower().min(b.lower()),a.upper().max(b.upper())
        # the pieces i and k were chosen with a margin; where a neighbouring piece applies, its value is added
        for m in range(i,k):l=l.min(s.y[m+1].lower());h=h.max(s.y[m+1].upper())
        if i<k and not lo<s.va[i+1]:                          # lo may lie beyond the knot i+1: include piece i+1
            a=s.at(i+1,lo);l=l.min(a.lower());h=h.max(a.upper())
        if i<k and not hi>s.va[k]:
            b=s.at(k-1,hi);l=l.min(b.lower());h=h.max(b.upper())
        return l,h
def boxes(A0,A1,nx):
    """groups of the cells of (|x1|,|x2|) in [0,6]^2: lower and upper bound of c c, probability"""
    g=[arb(6*i)/nx for i in range(nx+1)];p=[2*(Phi(-x)-Phi(-y)) for x,y in zip(g,g[1:])]
    c=lambda a,x:Phi(a/2-x)-Phi(-a/2-x)
    lo=[c(A0,x).lower() for x in g[1:]];hi=[c(A1,x).upper() for x in g[:-1]];out={}
    for i in range(nx):
        for k in range(i+1):
            l=(lo[i]*lo[k]).lower();h=(hi[i]*hi[k]).upper();q=p[i]*p[k]*(1 if i==k else 2);m=int(float(l)*200)
            if m in out:o=out[m];out[m]=(o[0].min(l),o[1].max(h),o[2]+q)
            else:out[m]=(l,h,q)
    return list(out.values())
def loss(X,d,e,A0,A1,nz,box):
    """upper bound of the mean loss over |z|,|x1|,|x2| <= 6 for s = d z, with the term in e = b eps"""
    tot=arb(0);g=[arb(6*i)/nz for i in range(nz+1)];one=arb(1)
    ai=lambda a,z:Phi(a-z)-Phi(-z);ak=lambda a,z:Phi(a+z)-Phi(z)
    for z0,z1 in zip(g,g[1:]):
        p=2*(Phi(-z0)-Phi(-z1));il=ai(A0,z0).min(ai(A0,z1)).lower();ih=ai(A1,(A1/2).max(z0).min(z1)).upper()
        kl=ak(A0,z1).lower();kh=ak(A1,z0).upper();S=[(d*z,(1+(d*z)**2).sqrt()) for z in(z0,z1)];acc=arb(0)
        for ml,mh,q in box:
            a,b=X.range((il*ml).lower(),(ih*mh).upper());c,h=X.range((kl*ml).lower(),(kh*mh).upper())
            l0,l1=(a-h).lower(),(b-c).upper();r=arb(0)
            need(l0>-1 and l1<1,'range of lambda')
            for l in(l0,l1):
                root=(one-l*l).sqrt()
                for x,y in S:r=r.max((y-root-x*l).upper())
            if e:
                t=b-X.top
                if not t<=0:r+=(e*z1*t.max(arb(0))).upper()
            acc+=q*r
        tot+=p*acc
    return tot
def price(s,nz,nx,ns):
    X=[Node(s,j) for j in(0,1)];absz=(2/PI).sqrt();total=arb(0);P6=Phi(-arb(6))
    tail=12*P6+4*phi(arb(6))+8*P6*absz
    for k in range(8):
        b=s.b[k];T0,T1=TIMES[k:k+2];h0,h1=s.hat[k],s.hat[k+1];c0,c1=s.chi[k],s.chi[k+1]
        terms=[(0,EPS[0],c0[0],c1[0]),(1,EPS[1],c0[1],c1[1]),(1,F(0),h0[1]-c0[1],h1[1]-c1[1])]
        need(h0[0]==c0[0] and h1[0]==c1[0],'chi_0 = phi_0')
        part=A(s.W[2])*f.affexp(T0,T1,h0[2],h1[2],-1)*((1-A(X2MAX)**2).sqrt()-A(X2MAX*b*s.tau[2])*absz)
        for i in range(ns):
            l,r=T0+(T1-T0)*i/ns,T0+(T1-T0)*(i+1)/ns;A0,A1=A(l).exp().lower(),A(r).exp().upper();box=boxes(A0,A1,nx)
            for j,e,u,v in terms:
                if not(u or v):continue
                d=b*(s.tau[j]+e);need(0<d and 3*d<=2,'size of d');ul,ur=u+(v-u)*i/ns,u+(v-u)*(i+1)/ns
                part+=A(s.W[j])*f.affexp(l,r,ul,ur,-1)*(f.rootmean(d)-loss(X[j],A(d),A(b*e) if e else 0,A0,A1,nz,box)-tail)
        total+=part/A(b);print('  price panel',k,(part/A(b)).lower().str(12),flush=True)
    return total
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--vmax',default='5.1017');ap.add_argument('--price',default='0.98724')
    ap.add_argument('--only',choices=['volume','price']);ap.add_argument('--nz',type=int,default=192);ap.add_argument('--nx',type=int,default=200)
    ap.add_argument('--ns',type=int,default=8);ap.add_argument('--nr',type=int,default=2300);ap.add_argument('--nt',type=int,default=32)
    ap.add_argument('--data',default=str(f.HERE/'035-pair.txt'));a=ap.parse_args();t0=time.time()
    need(min(a.nz,a.nx,a.ns,a.nr,a.nt)>0,'arguments')
    data=f.load(a.data);print('sha256 of the data',data[0]);s=f.Setup(data)
    if a.only!='price':
        V=volume(s,a.nr,a.nt).upper();print('V <=',V.str(15),' seconds %.1f'%(time.time()-t0),flush=True)
        need(V<=A(a.vmax),'V <= %s is not proved'%a.vmax)
    if a.only!='volume':
        D=price(s,a.nz,a.nx,a.ns).lower();print('price at the face midpoint >=',D.str(15),' seconds %.1f'%(time.time()-t0),flush=True)
        need(D>A(a.price),'price > %s is not proved'%a.price)
    if not a.only:print('quotient <=',(V/D).upper().str(15));need(V<A('5.17')*D,'quotient below 5.17')
    print('VERIFIED',' seconds %.1f'%(time.time()-t0))
if __name__=='__main__':
    try:main()
    except f.Reject as e:print('REJECTED:',e);sys.exit(1)
