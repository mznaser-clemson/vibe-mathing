"""Proves V > c*D for the lower bound c of the average perimeter of partitions into cells of volume at most one.

    python -B floor_flat.py                       target c = 5.164468, must end with VERIFIED and exit code 0
    python -B floor_flat.py --target 5.164469     must end with REJECTED and exit code 1
    python -B floor_flat.py --control NAME        NAME = proposal, badproposal, empty, slope, weight, sign (see CONTROLS below)
    options --nr N --nt N (cells in radius, and in time per panel, twice as many on panel 6)
            --tail        keeps the part of V at masses below the first positive knot, which is >= 0 by (C3) and is dropped by
                          default; then the targets 5.164472 and 5.164473 are verified and rejected
            --data FILE   any file other than the original 035-pair.txt is REJECTED before the computation, see DATA_SHA256
            --proposals FILE

Trusted input      035-pair.txt: exact rational data t, tau, v, W, P (values of K' at the mass knots), U.
Untrusted input    floor_proposals.json: step functions alpha, delta, numbers eta and cuts c. Every admissible choice gives a
                   valid bound; the program checks admissibility (integers in range, eta >= 1e-6, mass bound < c <= .9999).
Parameters         the exact rational constants SHIFT ... TIMES below. Every choice that passes the checks is valid.
Not checked here   inequality (I) for the data; this is the computation of 035-check.py --only cover. It is proved for the
                   original data file only, so the program compares the SHA-256 digest of its input with that of this file.
Trusted software   Python integers and fractions, python-flint (arb balls, fmpz matrices).

All decisions are made in exact rational numbers or with balls that contain the true values. An undecided comparison counts as
a failure. Sections, lemmas and symbols refer to part S4 of the Supplement."""
import sys,json,math,hashlib,time,argparse
from bisect import bisect_right
from fractions import Fraction as F
from pathlib import Path
from flint import arb,fmpq,fmpz,arb_mat,fmpz_mat,ctx
ctx.prec=110
HERE=Path(__file__).resolve().parent
SHIFT=F('0.016');CUT1,CUT2=F('0.58'),F('0.855');EPS=[F('0.00688'),F('0.0322')];CLAMP=36
TIMES=list(map(F,'1.488287 1.549869 1.610880 1.671599 1.731751 1.800875 1.870914 1.940429 1.981592'.split()))
CAP=F('0.9999');X2MAX=F(1,10**4)
class Reject(Exception):pass
def need(ok,why):
    if ok is not True:raise Reject(why)          # a ball comparison that is not decided returns False
def q2(x):x=F(x);return fmpq(x.numerator,x.denominator)
def A(x):return x if isinstance(x,arb) else arb(q2(x))
def ball(lo,hi):return A((lo+hi)/2)+arb(0,1)*A((hi-lo)/2)          # contains [lo,hi], rational ends
PI=arb.pi();S2=arb(2).sqrt();ROOT=(2*PI).sqrt()
def phi(x):return (-x*x/2).exp()/ROOT
def Phi(x):return (1+(x/S2).erf())/2
def union(xs):
    r=xs[0]
    for x in xs[1:]:r=r.union(x)
    return r

# ---------------------------------------------------------------- exact data
DATA_SHA256='1831c7405dc18cdf4f6f100edf4e39f7b8173a37f5bcf4d8222ccc60e8835725'
def load(path,control=None):
    raw=Path(path).read_bytes()
    need(hashlib.sha256(raw).hexdigest()==DATA_SHA256,'data file is not the one for which inequality (I) is proved (SHA-256 differs); nothing is computed')
    d=json.loads(raw)
    t,tau,v,W=[[F(x) for x in d[k]] for k in('t','tau','v','W')]
    Kp,U=[[[F(x) for x in row] for row in d[k]] for k in('P','U')]
    if control=='slope':Kp[1][20]*=F(101,100)
    if control=='weight':W[0]*=F(10001,10000)
    if control=='sign':U[2][50]=-U[2][50]
    n=len(v)
    need(len(t)==len(tau)==len(W)==len(Kp)==len(U)==3 and all(len(x)==n for x in Kp+U),'shape of the data')
    need(v[0]==0 and v[-1]==1 and all(a<b for a,b in zip(v,v[1:])) and t[0]<t[1]<t[2] and min(tau)>0 and min(W)>0,'order of the data')
    return hashlib.sha256(raw).hexdigest(),t,tau,v,W,Kp,U
def lin(v,y,x):
    """value at x of the function that is linear between the knots v with values y"""
    i=min(bisect_right(v,x),len(v)-1);return y[i-1]+(y[i]-y[i-1])*(x-v[i-1])/(v[i]-v[i-1])
class Setup:
    def __init__(s,data):
        _,t,tau,v,W,Kp,U=data;n=len(v);R3=range(3)
        s.v,s.W,s.tau=v,W,tau
        s.X=[[u/(2*w) for u in row] for row,w in zip(U,W)]
        need(all(row[0]==row[1]==0 for row in U),'U_j = 0 on [0,v_1]')
        need(all(x*x<=F('.4999')*y for row in s.X for x,y in zip(row,v)),'X_j^2 <= .4999 v')
        sg=[x+SHIFT for x in t]
        g1,g2=(sg[1]+c*(sg[2]-sg[1]) for c in(CUT1,CUT2))
        s.sig=[sg[0]+(sg[1]-sg[0])*i/4 for i in range(4)]+[sg[1],(sg[1]+g1)/2,g1,g2,sg[2]]
        hat=lambda j,x:lin(sg,[F(int(i==j)) for i in R3],x)
        s.hat=[[hat(j,x) for j in R3] for x in s.sig]
        peak1=hat(1,g1)
        def chi1(x):return hat(1,x) if x<=g1 else (peak1*(g2-x)/(g2-g1) if x<=g2 else F(0))
        s.chi=[[hat(0,x),chi1(x)] for x in s.sig]
        need(all(0<=c<=h for a,b in zip(s.chi,s.hat) for c,h in zip(a,b)),'0 <= chi <= phi')
        need(all(a<b for a,b in zip(TIMES,TIMES[1:])) and len(TIMES)==9,'time knots')
        s.b=[(TIMES[k+1]-TIMES[k])/(s.sig[k+1]-s.sig[k]) for k in range(8)]
        Y=[[U[j][min(i,CLAMP)] for i in range(n)] for j in(0,1)]
        # m at the nine knots, then H' at both ends of each panel, as values at the mass knots
        m=[[sum(h[j]*tau[j]*U[j][i] for j in R3)+sum(c[j]*EPS[j]*Y[j][i] for j in(0,1)) for i in range(n)] for h,c in zip(s.hat,s.chi)]
        s.m=m;s.H=[]
        for k in range(8):
            dm=[(y-x)/(TIMES[k+1]-TIMES[k]) for x,y in zip(m[k],m[k+1])]
            s.H.append([[sum(s.hat[e][j]*Kp[j][i] for j in R3)/s.b[k]-dm[i] for i in range(n)] for e in(k,k+1)])
        down=lambda y:all(a>=b for a,b in zip(y,y[1:]))
        for k,(a,b) in enumerate(s.H):need(down(a) and down(b),'(C1) H concave, panel %d'%k)
        need(down([-x for x in m[0]]),'(C1) M at T_0 convex');need(down(m[8]),'(C1) M at T_8 concave')
        for y in [*(x for p in s.H for x in p),[-x for x in m[0]],m[8]]:need(y[0]==y[1]>=0,'(C3)')
        for j in R3:                                  # (C2) on [0,CAP]; all functions are linear between these points
            pts=[(x,y) for x,y in zip(v,s.X[j]) if x<=CAP]+[(CAP,lin(v,s.X[j],CAP))];top=s.X[j][CLAMP]
            if j==2:need(all(-X2MAX<=y<=0 for _,y in pts),'(C2) X_2')
            else:need(all(y>=0 and (y<=top if x<=v[CLAMP] else y>=top) for x,y in pts),'(C2) X_%d'%j)
        need(v[CLAMP]<CAP,'(C2) clamp')
        need(mass(TIMES[-1])<A(CAP),'largest mass below the cap')
RAD=(3/(4*PI)).root(3)
def mass(t):
    """p(t), the Gaussian mass of the centred ball of volume one"""
    x=RAD*A(t).exp();return 2*Phi(x)-1-2*x*phi(x)

# ---------------------------------------------------------------- numerator V
class Piecewise:
    """g(v,s) with g = 0 at v = 0 and g' linear between the knots; g' = values y (balls or points) at the knots"""
    def __init__(s,v,va,y):
        s.v=v;s.va=va;s.y=y;s.k=[(y[i+1]-y[i])/(va[i+1]-va[i]) for i in range(len(y)-1)]
        s.g=[arb(0)]
        for i in range(len(y)-1):s.g.append(s.g[-1]+(y[i]+y[i+1])*(va[i+1]-va[i])/2)
    def first(s,i,q):return s.y[i]+s.k[i]*(q-s.va[i])
    def value(s,i0,i1,q):
        r=None
        for i in range(i0,i1+1):
            d=q-s.va[i];x=s.g[i]+d*(s.y[i]+s.k[i]*d/2);r=x if r is None else r.union(x)
        return r
    def dfirst(s,i0,i1,lo,hi):
        """encloses g' on [lo,hi]"""
        r=s.first(i0,lo).union(s.first(i1,hi))
        for i in range(i0+1,i1+1):r=r.union(s.y[i])
        return r
    def dsecond(s,i0,i1):return s.k[i0] if i0==i1 else union(s.k[i0:i1+1])
class Radial:
    """derivatives of q(r,t) = mass of the unit ball seen from distance r at width exp(-t), for balls r, t"""
    def __init__(s,w):
        s.w=w;s.Rw=RAD/w;s.BB=s.Rw;s.w3=RAD/(w*w)
    def q(s,r):
        w=s.w;a=(RAD-r)/w;c=(RAD+r)/w;return Phi(a)-Phi(-c)-w/r*(phi(a)-phi(c))
    def derivs(s,r):
        w=s.w;a=(RAD-r)/w;c=(RAD+r)/w;fa=phi(a);fc=phi(c);ir=1/r
        x=w*ir*ir;y=RAD*ir/w
        qr=fa*(x-y)-fc*(x+y)
        C1=-2*x*ir-ir/w*(1+s.Rw*s.Rw);C2=2*y*ir+s.w3/w
        qrr=fa*(C1+C2)+fc*(C2-C1)
        AA=w*ir+RAD*y;B=s.BB;At=AA-2*w*ir                # q_t = AA*(fa-fc)-B*(fa+fc); AA_t = -w/r+R^2/(wr); B_t = B
        qt=fa*(AA-B)-fc*(AA+B)
        qtt=fa*(At-B-a*a*(AA-B))+fc*(c*c*(AA+B)-At-B)
        return qr,qrr,qt,qtt
def numerator(s,nr,nt,tail):
    v=s.v;va=[A(x) for x in v];vf=[float(x) for x in v];last=len(v)-2
    r0,r1=F('.02'),F('1.92');dr=(r1-r0)/nr
    edge=[A(r0+dr*i) for i in range(nr+1)];mid=[A(r0+dr*(2*i+1)/2) for i in range(nr)];hr=A(dr/2)*arb(0,1)
    cellr=[x+hr for x in mid];dr24=A(dr*dr/24);fourpi=4*PI;v1=va[1]
    def seg(lo,hi):
        """segments of the mass knots that can meet [lo,hi]; the margin covers the conversion to double precision"""
        a=float(lo);b=float(hi);e=1e-14
        return max(0,min(last,bisect_right(vf,a-e)-1)),max(0,min(last,bisect_right(vf,b+e)-1))
    # a few extra segments only widen the enclosures
    def ends():
        """integral of 4 pi r^2 M_{T_8}(q) minus the same for M_{T_0}"""
        out=arb(0)
        for t,y,sign in((TIMES[-1],s.m[8],1),(TIMES[0],s.m[0],-1)):
            w=(-A(t)).exp();Q=Radial(w);M=Piecewise(v,va,[A(x) for x in y]);acc=arb(0)
            hi=mass(t);lo=Q.q(edge[0]);i0,i1=seg(lo.lower(),hi.upper())
            b=lo.union(hi);core=M.value(i0,i1,b)*fourpi*A(r0**3/3)
            for i in range(nr):
                if Q.q(edge[i])<v1:break                     # M = 0 on [0,v_1]
                r=cellr[i];q=Q.q(mid[i]);qr,qrr,_,_=Q.derivs(r);rg=q+qr*hr;l,h=rg.lower(),rg.upper();i0,i1=seg(l,h)
                d1=M.dfirst(i0,i1,l,h);d2=M.dsecond(i0,i1);val=M.value(i0,i1,q)+d1*(rg-q)
                sec=2*val+4*r*d1*qr+r*r*(d2*qr*qr+d1*qrr)
                j0,j1=seg(q.lower(),q.upper())
                acc+=mid[i]*mid[i]*M.value(j0,j1,q)+dr24*sec
            else:raise Reject('radius too small')
            out+=sign*(acc*fourpi*A(dr)+core)
        return out
    parts=[]
    for k in range(8):
        Ha,Hb=s.H[k];T0,T1=TIMES[k],TIMES[k+1];n=2*nt if k==6 else nt;dt=(T1-T0)/n
        y0=[A(x) for x in Ha];yd=[A((b-a)/(T1-T0)) for a,b in zip(Ha,Hb)]
        HD=Piecewise(v,va,yd)                                # time derivative of H at fixed mass
        ht=A(dt/2)*arb(0,1);dt24=A(dt*dt/24);area=A(dr*dt)*fourpi;tot=arb(0)
        for c in range(n):
            tm=T0+dt*(2*c+1)/2;lo,hi=T0+dt*c,T0+dt*(c+1);tb=ball(lo,hi)
            Hm=Piecewise(v,va,[a+d*A(tm-T0) for a,d in zip(y0,yd)]);Hr=Piecewise(v,va,[a+d*(tb-A(T0)) for a,d in zip(y0,yd)])
            Qm=Radial((-A(tm)).exp());Qr=Radial((-tb).exp());Qlo=Radial((-A(lo)).exp());Qhi=Radial((-A(hi)).exp())
            # core r < r0: q falls in r and, for r < R, rises in t
            a,b=Qlo.q(edge[0]),mass(hi);i0,i1=seg(a.lower(),b.upper())
            tot+=Hr.value(i0,i1,a.union(b))*fourpi*A(r0**3/3)*A(dt)
            acc=arb(0);small=False
            for i in range(nr):
                r=cellr[i];q=Qm.q(mid[i]);qr,qrr,qt,qtt=Qr.derivs(r);rg=q+qr*hr+qt*ht
                if rg.upper()<v1 and not tail:
                    # q falls in r, so this cell and all later ones are below the first knot; the rest is >= 0 by (C3)
                    small=True;break
                l,h=rg.lower(),rg.upper();i0,i1=seg(l,h)
                d1=Hr.dfirst(i0,i1,l,h);d2=Hr.dsecond(i0,i1);val=Hr.value(i0,i1,q)+d1*(rg-q);e1=HD.dfirst(i0,i1,l,h)
                sr=2*val+4*r*d1*qr+r*r*(d2*qr*qr+d1*qrr)
                st=r*r*(2*e1*qt+d2*qt*qt+d1*qtt)
                j0,j1=seg(q.lower(),q.upper())
                acc+=mid[i]*mid[i]*Hm.value(j0,j1,q)+dr24*sr+dt24*st
            need(small or tail and rg.upper()<v1,'radius too small')
            tot+=acc*area
        parts.append(tot);print('  V panel',k,tot.str(18),flush=True)
    e=ends();print('  V ends   ',e.str(18),flush=True);parts.append(e)
    return sum(parts,arb(0))

# ---------------------------------------------------------------- denominator D
def affexp(l,r,fl,fr,c):
    """integral over [l,r] of (affine function with end values fl, fr) times exp(c t)"""
    l,r,fl,fr=map(F,(l,r,fl,fr));g=(fr-fl)/(r-l);el,er=(A(l)*c).exp(),(A(r)*c).exp()
    return (A(fr)*er-A(fl)*el)/c-A(g)*(er-el)/(c*c)
def rootmean(d):
    """E sqrt(1+d^2 Z^2) = e^x (K_0(x)+K_1(x)) / (2 d sqrt(2 pi)), x = 1/(4 d^2); substitute d z = sinh(s)"""
    d=A(d);x=1/(4*d*d);return x.exp()*(x.bessel_k(0)+x.bessel_k(1))/(2*d*ROOT)
def up(x,bits):
    """integer >= x*2^bits for a ball x"""
    return int(((x*arb(2)**bits).upper()).ceil().unique_fmpz())
class Tables:
    """Kernel factors on the grid of step 1/32 in [-5,10] x [0,32], rounded up to integers times 2^-BITS"""
    BITS=70;N=32;TERMS=80
    def __init__(s):
        N=s.N;z=[1+F(i,20) for i in range(81)];r=[F(i,4) for i in range(49)];P=[Phi(A(x)) for x in z]
        s.pz=[2*(b-a) for a,b in zip(P,P[1:])]
        s.zbar=[2*(phi(A(a))-phi(A(b)))/p for a,b,p in zip(z,z[1:],s.pz)]
        s.pr=[(-A(a)).exp()-(-A(b)).exp() for a,b in zip(r,r[1:])]
        s.na=15*N+1;s.nu=32*N+1;rows=[]
        for i in range(s.na):
            a=A(F(i,N)-5);c=(-a*a/4).exp()/PI.sqrt();e=[Phi(S2*(A(x)-a/2)) for x in z]
            rows+=[max(0,up(c*(q-p),s.BITS)) for p,q in zip(e,e[1:])]
        s.Z=fmpz_mat(s.na,80,rows)
        # Q_k(2r) for k < TERMS, then 2^(-k-1)(Q_k(2r')-Q_k(2r''))
        col=[]
        for x in r:
            x=2*A(x);term=(-x).exp();acc=term;c=[acc]
            for k in range(1,s.TERMS):term=term*x/k;acc+=term;c.append(acc)
            col.append(c)
        G=arb_mat(s.TERMS,48,[(col[m][k]-col[m+1][k])*arb(2)**(-k-1) for k in range(s.TERMS) for m in range(48)])
        pois=[]
        for i in range(s.nu):
            u=A(F(i,N));x=(-u).exp();pois.append(x)
            for k in range(1,s.TERMS):x=x*u/k;pois.append(x)
        E=arb_mat(s.nu,s.TERMS,pois)*G
        rest=arb(2)**(-s.TERMS-1)                            # omitted terms: sum_{k>=80} Poisson(k) 2^(-k-1) <= 2^-81
        s.R=fmpz_mat(48,s.nu,[max(0,up(E[i,m]+rest,s.BITS)) for m in range(48) for i in range(s.nu)])
        # beta < 1e-6 outside the grid rectangle, for 0 <= alpha <= 10, support 1 <= z
        lim=A(F(1,10**6))
        need(10*phi(arb(6))<lim and 10*arb(-25).exp()/PI.sqrt()<lim and 5*arb(-16).exp()/PI.sqrt()<lim,'domain of the kernel')
def saving(s,tab,prop,j,k,i,n):
    """ball for W_j * integral over the piece of chi_j e^-t G_j dt, formula (saving) of S4.4 with Lemma S4.4"""
    al,de,eta,c=prop['alpha'],prop['delta'],prop['eta'],prop['c']
    ok=lambda g:len(g)==80 and all(len(x)==48 and all(type(y) is int and 0<=y<=10**11 for y in x) for x in g)
    need(type(eta) is int and eta>=10**4 and type(c) is int and ok(al) and ok(de),'proposal: range')
    l=TIMES[k]+(TIMES[k+1]-TIMES[k])*i/n;r=l+(TIMES[k+1]-TIMES[k])/n;cut=F(c,10**5)
    need(0<cut<=CAP and mass(r)<A(cut),'proposal: cut')
    # exact maximum of delta X - alpha v on [0,cut], with X rounded up and v rounded down to multiples of 2^-50
    pts=[(x,y) for x,y in zip(s.v,s.X[j]) if x<cut]+[(cut,lin(s.v,s.X[j],cut))]
    q=[(math.floor(x*2**50),math.ceil(y*2**50)) for x,y in pts]
    d=s.b[k]*(s.tau[j]+EPS[j]);da=A(d);rem=A(d*d/3200);unit=A(F(1,10**10));unit2=A(F(1,10**10*2**50));gain=arb(0);mean=arb(0)
    for a in range(80):
        x=da*tab.zbar[a];f=(1+x*x).sqrt();row=arb(0);ra=arb(0)
        for m in range(48):
            al1,de1=al[a][m],de[a][m]
            if al1==0==de1:continue
            e=de1*unit;y=x-e
            P=max(de1*Y-al1*X for X,Y in q)
            row+=tab.pr[m]*(f-(1+y*y).sqrt()-e*rem-P*unit2);ra+=tab.pr[m]*al1
        gain+=tab.pz[a]*row;mean+=tab.pz[a]*ra
    mean*=unit
    # trapezoid sum of (beta-eta)_+ in exact integers; beta is rounded up
    B=(tab.Z*fmpz_mat(80,48,[x for row in al for x in row])*tab.R).entries();L=eta<<(2*tab.BITS);tot=0;nu=tab.nu
    for a in range(tab.na):
        row=B[a*nu:(a+1)*nu];x=sum([int(y-L) for y in row if y>L])
        half=sum(int(y-L) for y in(row[0],row[-1]) if y>L);x=2*x-half        # twice the trapezoid sum in u
        tot+=x if 0<a<tab.na-1 else F(x,2)
    trap=A(F(tot)/(2*tab.N**2*10**10*2**(2*tab.BITS)))
    e=A(F(1,8*tab.N**2));trap+=mean*(e/2+A(F('1.14'))*e*(1+2*e))
    chi=lambda t:s.chi[k][j]+(s.chi[k+1][j]-s.chi[k][j])*(t-TIMES[k])/(TIMES[k+1]-TIMES[k])
    return A(s.W[j])*((gain-trap)*affexp(l,r,chi(l),chi(r),-1)-eta*unit/(2*PI)*affexp(l,r,chi(l),chi(r),2))
def denominator(s,props):
    tab=Tables();byplace={};absz=(2/PI).sqrt();total=arb(0);plain=arb(0);save=arb(0)
    for p in props['pieces']:
        key=(p['node'],p['panel'],p['piece']);need(key not in byplace,'proposal listed twice');byplace[key]=p
    for k in range(8):
        T=TIMES[k:k+2];b=s.b[k];w=lambda a,c:affexp(*T,a,c,-1)
        h=[w(s.hat[k][j],s.hat[k+1][j]) for j in range(3)];c0,c1=[w(s.chi[k][j],s.chi[k+1][j]) for j in(0,1)]
        row=arb(0)
        if s.hat[k][0] or s.hat[k+1][0]:row+=A(s.W[0])*c0*rootmean(b*(s.tau[0]+EPS[0]))
        row+=A(s.W[1])*(c1*rootmean(b*(s.tau[1]+EPS[1]))+(h[1]-c1)*rootmean(b*s.tau[1]))
        row+=A(s.W[2])*h[2]*(1+A(X2MAX*b*s.tau[2])*absz)
        g=arb(0)
        for j in(0,1):
            if not(s.chi[k][j] or s.chi[k+1][j]):continue
            n=next((p['pieces'] for p in props['pieces'] if p['node']==j and p['panel']==k),0)
            for i in range(n):                                 # a missing piece would only lose its saving
                p=byplace.get((j,k,i))
                if p is not None:need(p['pieces']==n,'proposal: pieces');g+=saving(s,tab,p,j,k,i,n)
        plain+=row/A(b);save+=g/A(b);part=(row-g)/A(b);total+=part;print('  D panel',k,part.str(24),flush=True)
    print('  D without savings',plain.str(20),' savings',save.str(20),flush=True)
    return total
CONTROLS=dict(proposal='alpha raised by 0.5 in one cell of one piece; the bound stays valid and may be weaker',
 empty='no step functions at all; D is then the value without savings, which is valid but too large',
 badproposal='one negative value of delta; must be rejected',slope='K_1 prime at knot 20 times 1.01; (C1) must fail',
 weight='W_0 times 1.0001; the final comparison must fail',sign='sign of U_2 at knot 50 changed; an exact condition must fail')
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--target',default='5.164468');ap.add_argument('--control',choices=list(CONTROLS))
    ap.add_argument('--nr',type=int,default=4600);ap.add_argument('--nt',type=int,default=128);ap.add_argument('--tail',action='store_true')
    ap.add_argument('--data',default=str(HERE/'035-pair.txt'));ap.add_argument('--proposals',default=str(HERE/'floor_proposals.json'))
    a=ap.parse_args();t0=time.time();target=F(a.target)
    need(a.nr>0 and a.nt>0 and target>0,'arguments')
    if a.control:print('CONTROL',a.control,':',CONTROLS[a.control])
    data=load(a.data,a.control);print('sha256 of the data     ',data[0])
    raw=Path(a.proposals).read_bytes();print('sha256 of the proposals',hashlib.sha256(raw).hexdigest());props=json.loads(raw)
    if a.control=='proposal':props['pieces'][0]['alpha'][20][2]+=5*10**9
    if a.control=='badproposal':props['pieces'][0]['delta'][20][2]=-1
    if a.control=='empty':props['pieces']=[]
    s=Setup(data);print('exact conditions (C1), (C2), (C3) and X_j^2 <= .4999 v hold; largest mass',mass(TIMES[-1]).str(12),flush=True)
    D=denominator(s,props);print('D in',D.str(30),' seconds %.1f'%(time.time()-t0),flush=True)
    V=numerator(s,a.nr,a.nt,a.tail);print('lower end of V',V.lower().str(30),' seconds %.1f'%(time.time()-t0))
    print('decimals of the text: V > 5.10111784',V>A('5.10111784'),'; D < 0.98773331651491',D<A('0.98773331651491'),
          '; 5.10111784 - 5.164468*0.98773331651491 > 7.3e-7',F('5.10111784')-F('5.164468')*F('0.98773331651491')>F('7.3e-7'))
    need(D>0,'D > 0');diff=V-A(target)*D;print('V - target*D >=',diff.lower().str(8),'  lower end of V/D',(V/D).lower().str(20))
    need(diff>0,'V > %s D is not proved'%a.target)
    need(a.control not in('slope','weight','sign'),'control run with changed data; nothing is certified')
    print('VERIFIED: V >',a.target,'* D',' seconds %.1f'%(time.time()-t0))
if __name__=='__main__':
    try:main()
    except Reject as e:print('REJECTED:',e);sys.exit(1)
