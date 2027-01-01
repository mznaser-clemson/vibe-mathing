"""035-check.py : complete ball arithmetic certificate for the pair 035-pair.txt (text: 035-proof.md, Part IV).
Copy of 033-check.py. Only the names, hashes, the constant 5.161 and the size of the optional margin (2e-6) differ; all mathematics is unchanged.

One command:      python -B 035-check.py            (full certificate, controls and mutation tests)
Parts:            python -B 035-check.py --only cover|margin|value|controls|mutations [--threads n]
Needs only Python and python-flint.  Every inequality that counts is decided by Arb balls or exact rational numbers.
The hint file (rules, multipliers, box trees) is untrusted: it can only make the check fail.
"""
import sys,os,json,math,time,hashlib,bisect,flint
from fractions import Fraction as Fr
from multiprocessing import Pool
from flint import arb,arb_mat,acb,arb_series,fmpq,ctx
HERE=os.path.dirname(os.path.abspath(__file__))
PAIR=os.path.join(HERE,'035-pair.txt');HINTS=os.path.join(HERE,'035-hints.txt')
SHA='1831c7405dc18cdf4f6f100edf4e39f7b8173a37f5bcf4d8222ccc60e8835725'
class Fail(Exception):pass
def need(c,msg):
    if c is not True:raise Fail(msg)          # only a certified True passes
ctx.prec=128
def A(x):return arb(fmpq(x.numerator,x.denominator))
def F2(x):return Fr(float(x))                  # exact value of a double
PI=arb.pi();IPI=1/(2*PI).sqrt();IS2=1/arb(2).sqrt()
def Phi(q):return ((-q)*IS2).erfc()/2
def phi(q):return (-(q*q)/2).exp()*IPI
def up(x):                                     # double >= x
    f=float(x.upper())
    while not arb(f)>=x:f=math.nextafter(f,math.inf)
    return f
def dn(x):return -up(-x)
def cl(x,n):return math.ceil(x*10**n)/10**n      # display only: decimal rounded up
def fl(x,n):return math.floor(x*10**n)/10**n     # display only: decimal rounded down
GOAL=Fr(5161,10**3)                          # the constant of the theorem
PARTS=('all','cover','margin','value','controls','mutations')
def amax(l):
    m=l[0]
    for a in l[1:]:m=m.max(a)
    return m
# ------------------------------------------------------------------ 1. the pair and the exact side conditions
class Pair:
    def __init__(s,S):
        q=lambda a:[Fr(x) for x in a];s.t,s.tau,s.v,s.W=q(S['t']),q(S['tau']),q(S['v']),q(S['W']);s.P=[q(p) for p in S['P']];s.U=[q(p) for p in S['U']];v=s.v
        s.K=[]
        for p in s.P:
            k=[Fr(0)]
            for i in range(len(v)-1):k.append(k[-1]+(v[i+1]-v[i])*(p[i]+p[i+1])/2)
            s.K.append(k)
MS=16;LMAX=Fr(4999,10000)                      # v_*=v[16]; x^2/v<=.4999
def side(D,log):
    v,t,tau,P,U,n=D.v,D.t,D.tau,D.P,D.U,len(D.v);J=len(t)
    need(J==3 and len(tau)==len(D.W)==len(P)==len(U)==3 and all(len(a)==n for a in P+U),'shape of the data')
    need(v[0]==0 and v[-1]==1 and all(a<b for a,b in zip(v,v[1:])) and Fr(1,2) in v,'mass nodes')
    need(all(a<b for a,b in zip(t,t[1:])) and all(a>0 for a in tau+D.W),'t, tau, W')
    for j in range(J):
        need(all(U[j][i]==0 for i in range(MS+1)) and P[j][0]==P[j][1],'U=0 on [0,v_*], K linear on [0,delta], node %d'%j)
        need(all((U[j][i]/(2*D.W[j]))**2<=LMAX*v[i] for i in range(n)),'(2), node %d'%j)     # x^2/v is convex on a segment
        need(D.K[j][-1]<0 and P[j][0]>0,"K(1)<0, K'(0)>0, node %d"%j)
    need(all(a<=b for a,b in zip(U[0],U[0][1:])),'M convex at the first node');need(all(a>=b for a,b in zip(U[2],U[2][1:])),'M concave at the last node')
    for p in range(J-1):
        h=t[p+1]-t[p];m=[(tau[p+1]*U[p+1][i]-tau[p]*U[p][i])/h for i in range(n)]
        for q in (p,p+1):
            sl=[P[q][i]-m[i] for i in range(n)];need(all(a>=b for a,b in zip(sl,sl[1:])),'H concave, panel %d end %d'%(p,q))
    u0=[-D.K[j][-1]/(2*max(abs(a) for a in P[j])) for j in range(J)]
    log('exact side conditions of Theorem II and (2): true;  K(1)+2u max|K\'|<0 for u < '+', '.join('%.4e'%fl(float(a),10) for a in u0));return u0
# ------------------------------------------------------------------ 2. functions of z=log s, s=-log Phi(q)
KT0,KT1=-368,60;NK=KT1-KT0;J0,NJ=8,1070;IO=8   # bins t in [e^(k/16),e^((k+1)/16)]; columns w=e^((8-j)/64); Taylor order
MLO=4*KT0+J0-(NJ-1);MHI=4*(KT1-1)+J0+20         # z=m/64, m=MLO..MHI
def mlogPhi(q):return -(-(q*IS2).erfc()/2).log1p() if q>0 else -((-q*IS2).erfc()/2).log()
def Qball(s,q):
    for _ in range(80):
        d=((mlogPhi(q)-s)*Phi(q)/phi(q)).mid();q=(q+d).mid()
        if abs(d)<arb(2)**-100:break
    e=arb(2)**-88;need(mlogPhi(q-e)>s and s>mlogPhi(q+e),'enclosure of Q');return arb(q,e)
def taylor(s0,M0,Y0,n):                         # coefficients in z: M'=sM-D, Y'=M-Y, D=1/Y, s'=s
    s=[s0]
    for i in range(1,n+1):s.append(s[-1]/i)
    M,Y,D=[M0],[Y0],[1/Y0]
    for i in range(n):
        Y.append((M[i]-Y[i])/(i+1));M.append((sum((s[l]*M[i-l] for l in range(i+1)),arb(0))-D[i])/(i+1))
        D.append(-D[0]*sum((Y[l]*D[i+1-l] for l in range(1,i+2)),arb(0)))
    return M,Y
class Tables:
    def __init__(T,log):
        t0=time.time();q=arb(8.6);s=[];Q=[];r=[]
        for m in range(MLO,MHI+5):
            x=(arb(m)/64).exp();q=Qball(x,q.mid());s.append(x);Q.append(q);r.append(phi(q)*x.exp())
        M=[a+b for a,b in zip(Q,r)];Y=[b/a for a,b in zip(s,r)];n=MHI-MLO+1
        need(all(M[i]>M[i+1] and r[i]<r[i+1] and Y[i]>Y[i+1] and s[i]*M[i]<r[i] for i in range(n)),'monotone tables')
        hull=lambda i,l:(s[i].union(s[i+l]),M[i].union(M[i+l]),(r[i]/s[i+l]).union(r[i+l]/s[i]))
        CM,CY=[],[]
        for i in range(n):
            a,b=taylor(s[i],M[i],Y[i],IO-1);c,d=taylor(*hull(i,4),IO);CM.append(a+[c[IO]]);CY.append(b+[d[IO]])      # Lagrange remainder on [z,z+1/16]
        y=arb(0).union(arb(1)/64)                              # bounds of M', M'', Y'' for z in [MLO/64,(MHI+1)/64], by the same expansions
        der=lambda c,l:abs(sum((math.perm(i,l)*c[i]*(y**(i-l) if i>l else 1) for i in range(l,IO+1)),arb(0)))
        T.C1M,T.C2M,T.C2Y=[arb(up(amax([der(c,l) for c in C]))) for C,l in ((CM,1),(CM,2),(CY,2))]
        h=arb(1)/16;mu,nu,T.p,T.t=[],[],[],[(arb(k)/16).exp() for k in range(KT0,KT1+1)]
        for k in range(NK):
            tk=T.t[k];T.p.append(-(-tk).exp()*(-(tk*h.expm1())).expm1())
            f=lambda i,l:acb.integral(lambda y,_:(-(tk*y.exp())).exp()*(tk*y.exp())**l*(y**i if i else 1),0,h).real
            mu.append([f(i,1) for i in range(IO+1)]);nu.append([f(i,2) for i in range(IO+1)])
            need(mu[-1][0].overlaps(T.p[-1]) and mu[-1][0].rad()<1e-25 and nu[-1][0].rad()<1e-25,'bin integrals')
        HM=(arb_mat(CM)*arb_mat(mu).transpose()).tolist();GJ=(arb_mat(CY)*arb_mat(nu).transpose()).tolist()
        ix=[[4*(KT0+k)+J0-j-MLO for j in range(NJ)] for k in range(NK)]
        T.HM=arb_mat([[HM[m][k] for m in ix[k]] for k in range(NK)]);T.GJ=arb_mat([[GJ[m][k] for m in ix[k]] for k in range(NK)])
        T.w=[(arb(J0-j)/64).exp() for j in range(NJ)];T.M,T.Y=M,Y;T.Ph={};rad=max(float(HM[m][k].rad()) for k in range(NK) for m in ix[k][::50])
        log('tables: %d bins, %d columns, largest sampled radius %.1e; |M\'|<=%.6f |M\'\'|<=%.6f |Y\'\'|<=%.6f on z in [%.6f,%.6f]; %.0f s'%(NK,NJ,rad,cl(up(T.C1M),6),cl(up(T.C2M),6),cl(up(T.C2Y),6),MLO/64,(MHI+1)/64,time.time()-t0))
    def th(T,d):                                # Phi and phi at d/256
        if d not in T.Ph:q=arb(d)/256;T.Ph[d]=(Phi(q),phi(q))
        return T.Ph[d]
# ------------------------------------------------------------------ 3. data of one node, normalised by f=sqrt(2)W
class Node:
    def __init__(N,D,j,h0=.03,h1=.01):
        v,P,U,K=D.v,D.P[j],D.U[j],D.K[j];N.v,N.j=v,j;f=arb(2).sqrt()*A(D.W[j]);W2=2*D.W[j];N.seg=[]
        for i in range(len(v)-1):               # K=k0+k1 v+k2 v^2, x=U/(2W)=x0+sg v on segment i
            h=v[i+1]-v[i];k2=(P[i+1]-P[i])/(2*h);k1=P[i]-2*k2*v[i];sg=(U[i+1]-U[i])/h/W2;N.seg.append((K[i]-k1*v[i]-k2*v[i]**2,k1,k2,U[i]/W2-sg*v[i],sg))
        N.f=f;g=[v[1]];own=[]
        for i in range(1,v.index(Fr(1,2))):
            a,b=v[i],v[i+1];l=math.log(b/a);n=max(1,math.ceil(l/(h0 if i<MS else h1)))
            for m in range(1,n):g.append(F2(float(a)*math.exp(l*m/n)))
            g.append(b);own+=[i]*n
        need(g[0]==v[1] and g[-1]==Fr(1,2) and all(a<b for a,b in zip(g,g[1:])) and all(v[i]<=a and b<=v[i+1] for a,b,i in zip(g,g[1:],own)),'mass grid')
        N.g=g;N.ms=g.index(v[MS]);N.lg=[A(a).log() for a in g];N.gf=[float(a) for a in g]
        val=[(lambda s,a:(s[0]/a+s[1]+s[2]*a,s[3]+s[4]*a))(N.seg[i],a) for a,i in zip(g,own+[own[-1]])]
        N.kv=[A(a)/f for a,b in val];N.x=[A(b) for a,b in val];N.X2=[A(b*b/a) for a,(c,b) in zip(g,val)]
        need(all(b==0 for a,b in val[:N.ms+1]),'x=0 up to v_*')
        N.cell=[]                               # per cell: (log ratio)^2/8, bound of -(k0/v+k2 v)/f, sg v at both ends, x0^2/v+sg^2 v, |sg| v, max|x|
        for m,i in enumerate(own):
            k0,k1,k2,x0,sg=N.seg[i];a,b=g[m],g[m+1];hh=arb(up((N.lg[m+1]-N.lg[m])**2/8))
            N.cell.append((hh,A(max(-k0/a,-k0/b)+max(-k2*a,-k2*b))/f,A(sg*a),A(sg*b),A(x0*x0/a+sg*sg*b),A(abs(sg)*b),abs(N.x[m]).max(abs(N.x[m+1]))))
    def kx(N,i,v1):s=N.seg[i];return A(s[0]+s[1]*v1+s[2]*v1*v1)/N.f,s[3]+s[4]*v1
def cf(L):return 2/(1+(1-2*L).sqrt())
# region v_1<=v_*: no labels, plain race of all cells
def small(T,N,log):
    one=arb_mat([[arb(1)]*NK]);H=(one*T.HM).tolist()[0];G=(one*T.GJ).tolist()[0];C=[h-w*g for h,g,w in zip(H,G,T.w)];worst=None
    te=T.t[-1];tail=(2*A(N.v[MS])).sqrt()*(1+te)*(-te).exp();need(te>1 and T.t[0]<arb('.6'),'tail')
    for m in range(N.ms+1):
        b=N.kv[m]-interp(C,*place(N.lg[m]))+tail
        for c in N.cell[max(m-1,0):m+1] if m<N.ms else N.cell[m-1:m]:e=b+c[0]*amax([c[1],arb(0)]);need(e<0,'node %d: all masses at most v_*, grid mass %d'%(N.j,m));worst=e if worst is None else worst.max(e)
    return up(worst)
def place(lam):                                 # log w is replaced by a dyadic l with log w <= l <= log w+1e-15 ; column and exact weights of l
    need(lam.rad()<arb('1e-16'),'radius');m,e=lam.upper().man_exp();n=-((-int(m)*2**(60+int(e))) if e>=-60 else (-int(m))//2**(-60-int(e)));f=J0*2**60-64*n
    j=f>>60;t=Fr(f-(j<<60),2**60);need(0<=j<NJ-1 and 0<=t<1,'column range');return j,A(1-t),A(t)
def interp(C,j,a,b):return a*C[j]+b*C[j+1]
# ------------------------------------------------------------------ 4. one interval of v_1
class Interval:
    def __init__(I,T,N,va,vb,i1):
        I.T,I.N=T,N;I.v=(va,vb);I.uq=(1-va,1-vb);I.u=[A(a) for a in I.uq];I.i1=i1;cap=min(vb,1-va);need(cap<=Fr(1,2),'interval across 1/2')
        kx=[N.kx(i1,a) for a in I.v];I.k1=[a for a,b in kx];xq=[b for a,b in kx];I.x1=[A(a) for a in xq];I.D=A(vb-va);I.dx=A(xq[1]-xq[0]);I.k2=A(N.seg[i1][2])/N.f
        I.M=bisect.bisect_left(N.g,cap);need(N.g[I.M]>=cap,'cap');I.lab=range(N.ms,I.M+1) if cap>N.v[MS] else range(0);I.free=min(I.M,N.ms);need(I.free>=1,'free cells')
        lu=[a.log() for a in I.u];I.pos=[[place(N.lg[m]-l) for m in range(I.M+1)] for l in lu]
        I.mtop=math.ceil(64*float((N.lg[I.M]-lu[1]).upper())+1e-9);need(arb(I.mtop)/64>=N.lg[I.M]-lu[1] and I.mtop<=J0+16,'top column')
        if I.lab:I.mlab=math.floor(64*float((N.lg[N.ms]-lu[0]).lower())-1e-9);need(arb(I.mlab)/64<=N.lg[N.ms]-lu[0] and I.mlab>=J0-NJ+1,'label column');I.ru=lu[0]-lu[1]
        X=[N.x[m] for m in I.lab]+[arb(0)];sq=[a*a for a in I.x1]
        I.A=(min(dn(a) for a in X),max(up(a) for a in X));top=sq[0].max(sq[1])+I.u[0]*amax([N.X2[m] for m in I.lab]+[arb(0)])
        lo=arb(0) if xq[0]*xq[1]<=0 else sq[0].min(sq[1]);I.L=(max(0.,dn(lo)),min(up(top),up(A(LMAX))));I.xm=amax([abs(a) for a in X])
    def rule(I,S,E,H,G):                        # S,E,H,G: values of both ends; H,G at all columns
        T,N,u=I.T,I.N,I.u;R=type('Rule',(),{})();R.E=E;R.Z=[];R.b=[];R.a1=[];R.a2=[]
        fr=[N.cell[m][0]*u[0]*amax([N.cell[m][1],arb(0)]) for m in range(I.free)];fr=[amax(fr[max(m-1,0):m+1]) for m in range(I.free)]+[fr[-1]]
        R.t1=amax([sum((a*b*c for a,b,c in zip(S[e],T.p,T.t[1:])),arb(0)) for e in (0,1)]);Hs,Gs=[],[]
        for e in (0,1):
            g=lambda j,H=H[e],G=G[e]:H[j]-T.w[j]*G[j]                                       # N=H-wG, concave in log w
            b=[u[e]*N.kv[m]-(p[1]*g(p[0])+p[2]*g(p[0]+1)) for m,p in enumerate(I.pos[e])];R.Z.append(amax([b[m]+fr[m] for m in range(I.free+1)]))
            hm=[interp(H[e],*I.pos[e][m]) for m in I.lab];gm=[interp(G[e],*I.pos[e][m]) for m in I.lab]
            if I.lab:
                dh=arb(0,up(u[e]*(T.C2M/32768+T.C1M*arb('1e-15'))));dg=arb(0,up(R.t1*T.C2Y/32768+(gm[0]+1)*arb('1e-15')));hm=[a+dh for a in hm];gm=[a+dg for a in gm]
            x1=I.x1[e];R.b.append([b[m] for m in I.lab]);R.a1.append([N.x[m]*((N.x[m]-x1)*a+x1*c) for m,a,c in zip(I.lab,hm,gm)]);R.a2.append([N.x[m]*c for m,c in zip(I.lab,gm)]);Hs.append(hm);Gs.append(gm)
        dS=[abs(b-a)*p for a,b,p in zip(*S,T.p)];ix=4*KT0-MLO;R.dS=sum(dS,arb(0));R.dN=sum((d/T.Y[ix+4*(k+1)+I.mtop] for k,d in enumerate(dS)),arb(0))
        if I.lab:
            R.dH=sum((d*T.M[ix+4*k+I.mlab] for k,d in enumerate(dS)),arb(0));R.dG=sum((d*T.t[k+1]*T.Y[ix+4*k+I.mlab] for k,d in enumerate(dS)),arb(0))
            R.H=[a.max(b+T.C1M*u[1]*I.ru) for a,b in zip(*Hs)];q=u[0]/u[1];R.G=[a.max(b*q) for a,b in zip(*Gs)]
        return R
    def leaf(I,R,A1,A2,L1,L2,yA,yL):            # certified upper bound (as a double) of g on the box, for all masses and all v_1 of the interval
        T,N,u,x1=I.T,I.N,I.u,I.x1;Lm=(L1+L2)/2;need(L1<=Lm<=L2,'box');L=(arb(L1),arb(L2));Lm=arb(Lm);cp=[cf(a) for a in L];cm=cf(Lm);dc=cm*cm/(2*(1-2*Lm).sqrt());cn=[cm+dc*(a-Lm) for a in L];need(cn[0]>0 and L2<=.49991,'c')
        AV=(arb(A1),arb(A2));yA,yL=arb(yA),arb(yL);yp=yL.max(arb(0));c=cp[1];du=I.D/u[1];ad=abs(I.dx)
        Aab=amax([abs(a-b) for a in x1 for b in AV]);A2x=amax([abs(2*a-b) for a in x1 for b in AV])
        th=-2*I.k2*I.D*I.D+2*c*abs(R.E[1]-R.E[0])*ad*A2x+2*du*R.dN+2*yp*ad*ad;th0=th.max(arb(0))/8;out=[]
        if I.lab:
            Gm=R.G[0];xd=I.xm+amax([abs(a) for a in x1])
            th=th+c*I.xm*(2*ad*(R.dH+T.C1M*u[0]*du)+xd*(2*T.C1M*R.dS*du+(T.C2M+T.C1M)*u[0]*du*du))+c*I.xm*(2*ad*(R.dG+Gm*du)+Aab*(2*R.dG*du+(T.C2Y*R.t1+Gm)*du*du));th1=th.max(arb(0))/8;er=[]
            for i,m in enumerate(I.lab[:-1]):
                hh,ck,sa,sb,q2,sv,xm=N.cell[m];xl,xr=N.x[m],N.x[m+1];P1=sv*amax([abs(2*a-b) for a in (xl,xr) for b in x1]);P0=xm*amax([abs(a-b) for a in (xl,xr) for b in x1])
                X=(P1+2*sv*sv)*R.H[i]+2*P1*T.C1M*u[0]+P0*T.C2M*u[0]+Aab*(sv*R.G[i]+xm*T.C2Y*R.t1)
                er.append(hh*((ck*u[0]).max(ck*u[1])+(yA*sa).max(yA*sb)+yp*u[0]*q2+c*X).max(arb(0)))
            er=[amax(er[max(i-1,0):i+1]) for i in range(len(er))]+[er[-1]]
        for e in (0,1):
            k=I.k1[e]-R.E[e];xx=x1[e]*x1[e];T0=[R.E[e]*x1[e]*(x1[e]-a) for a in AV];cc=[(cp[l],cn[l],yL*(L[l]-xx)) for l in (0,1)]
            for a,t0 in zip(AV,T0):
                for p,n,q in cc:out.append(k+yA*a+q+(p*t0).max(n*t0)+R.Z[e]+th0)
            if I.lab:
                yu=yL*u[e];x=N.x;X2=N.X2
                for i,m in enumerate(I.lab):
                    b0=k+R.b[e][i]-yA*x[m]-yu*X2[m]+er[i]+th1;s1=R.a1[e][i];s2=R.a2[e][i]
                    for a,t0 in zip(AV,T0):
                        t=t0+s1-a*s2;b=b0+yA*a
                        for p,n,q in cc:out.append(b+q+(p*t if t>=0 else n*t if t<=0 else (p*t).max(n*t)))
        need(all(a<0 for a in out),'positive bound');return max(up(a) for a in out),len(out)

# ------------------------------------------------------------------ 5. rules and cover
def rules(T,pairs):                             # pairs: list of ((k0,kf,d..),(k0,kf,d..),(u_a,u_b)) -> S,E and the products with the tables
    S,E=[],[];zero=arb(0)
    for *r,u in pairs:
        for e in (0,1):
            k0,kf,d=r[e];need(0<=k0<=kf<NK and k0+len(d)==NK,'rule format');q=[zero]*k0+[T.th(a)[0] for a in d];x=sum((T.p[k]*T.th(a)[1] for k,a in enumerate(d,k0) if k!=kf),zero)
            q[kf]=zero;q[kf]=(A(u[e])-sum((a*b for a,b in zip(q,T.p)),zero))/T.p[kf]                  # exact mass u in the small cells
            y=arb(d[kf-k0])/256
            for _ in range(60):
                c=((q[kf]-Phi(y))/phi(y)).mid();y=(y+c).mid()
                if abs(c)<arb('1e-14'):break
            z=arb('1e-12');need(Phi(y-z)<q[kf] and q[kf]<Phi(y+z),'mass of the last bin');E.append(x+T.p[kf]*phi(arb(y,z)));S.append(q)
    m=arb_mat(S);return S,E,(m*T.HM).tolist(),(m*T.GJ).tolist()
def parse(lines):                               # one interval: 'i a b n', 2n rule lines, tree line
    h=lines[0].split();rl=[]
    for l in lines[1:-1]:
        a=l.split();need(a[0]=='r','hint format');d=[int(a[3])]
        for x in a[4:]:d.append(d[-1]+int(x))
        rl.append((int(a[1]),int(a[2]),d))
    need(h[0]=='i' and len(rl)==2*int(h[3]) and lines[-1][:2]=='t ','hint format');return h[1],h[2],[(rl[2*i],rl[2*i+1]) for i in range(int(h[3]))],lines[-1].split()[1:]
def endpoint(D,a):return D.v[int(a[1:])] if a[0]=='n' else F2(a)
_T=None
def tables(log=lambda *a:None):
    global _T
    if _T is None:ctx.prec=128;_T=Tables(log)
    return _T
def chunk(a):                                   # a: pair as JSON object, node, list of intervals ; returns statistics and failures
    S,j,items=a;T=tables();ctx.prec=64;D=Pair(S);N=Node(D,j);res=[];bad=[];k=0;wd=0
    while k<len(items):
        batch=[];pr=[]
        while k<len(items) and len(pr)<80:
            va,vb,rl,tk=parse(items[k]);va,vb=endpoint(D,va),endpoint(D,vb);batch.append((va,vb,len(pr),len(rl),tk));pr+=[(x,y,(1-va,1-vb)) for x,y in rl];k+=1
        try:RS,RE,RH,RG=rules(T,pr)
        except Fail as x:bad.append(('rules',str(x)));continue
        for va,vb,o,nr,tk in batch:
            try:
                i1=bisect.bisect_right(D.v,va)-1;need(D.v[i1]<=va<vb<=D.v[i1+1],'interval crosses a mass node');I=Interval(T,N,va,vb,i1)
                R=[I.rule(RS[2*(o+r):2*(o+r)+2],RE[2*(o+r):2*(o+r)+2],RH[2*(o+r):2*(o+r)+2],RG[2*(o+r):2*(o+r)+2]) for r in range(nr)]
                it=iter(tk);st=[(*I.A,*I.L)];leaves=0;ev=0;w=-9.
                while st:                       # preorder: every box is split into two closed boxes or bounded
                    A1,A2,L1,L2=st.pop();c=next(it)
                    if c=='=':
                        r,yA,yL=int(next(it)),float(next(it)),float(next(it));need(0<=r<nr,'rule index');b,n=I.leaf(R[r],A1,A2,L1,L2,yA,yL);leaves+=1;ev+=n;w=max(w,b)
                    else:
                        x=float(next(it));need(c in ('A','L') and (A1<x<A2 if c=='A' else L1<x<L2),'split')
                        st+=[(x,A2,L1,L2),(A1,x,L1,L2)] if c=='A' else [(A1,A2,x,L2),(A1,A2,L1,x)]
                need(next(it,None) is None,'unused tree entries');res.append((va,vb,leaves,ev,w,max(up(a) for a in RE[2*o:2*(o+nr)])))      # w<0, so F/(f E)<=w/max E
            except (Fail,StopIteration) as x:bad.append((float(va),float(vb),str(x) or 'tree ends early'))
    return j,res,bad
def readhints(fn):
    L=open(fn).read().split('\n');need(L[1]=='bins %d %d d 256'%(KT0,KT1) and L[-2]=='end','hint header');H={};k=2
    while L[k]!='end':
        a=L[k].split();need(a[0]=='node','hint format');it=[];k+=1
        for _ in range(int(a[2])):n=2*int(L[k].split()[3])+2;it.append(L[k:k+n]);k+=n
        H[int(a[1])]=it
    return H
def cover(S,H,nodes,log,pool,part=None):
    """all v_1 in [v_*,1-u) for the nodes; part: test interval labels only (no gap check)"""
    D=Pair(S);ok=True;tot=[0,0,0]
    for j in nodes:
        t0=time.time();it=H[j] if part is None else [x for x in H[j] if part(j,x[0].split())];n=max(1,len(it)//40+1);ch=[(S,j,it[k:k+n]) for k in range(0,len(it),n)]
        out=list(pool.imap(chunk,ch)) if pool else [chunk(c) for c in ch];res=[r for o in out for r in o[1]];bad=[b for o in out for b in o[2]]
        if part is None and not bad:            # no gap in v_1
            u0=-D.K[j][-1]/(2*max(abs(a) for a in D.P[j]));need(res[0][0]==D.v[MS] and all(a[1]==b[0] for a,b in zip(res,res[1:])) and 1-res[-1][1]<u0 and len(res)==len(it),'gap in v_1, node %d'%j)
        ok&=not bad;w=max(res,key=lambda r:r[4]/r[5]) if res else None;tot=[a+b for a,b in zip(tot,(len(res),sum(r[2] for r in res),sum(r[3] for r in res)))]
        if part is None or res:log('node %d: %d intervals of v_1, %d boxes, %d corner values, failures %d'%(j,len(it),sum(r[2] for r in res),sum(r[3] for r in res),len(bad))+(', F/(f E) <= %.7f, largest for v_1 in [%.8f,%.8f], range [%.6f, 1-%.4e]'%(cl(w[4]/w[5],7),w[0],w[1],float(res[0][0]),float(1-res[-1][1])) if res else '')+'; %.0f s'%(time.time()-t0))
        for b in bad[:3]:log('   FAILED '+repr(b))
        for r in res if part is None else []:
            if (j,)==((1,) if r[0]<=Fr(468,1000)<r[1] else (0,) if r[0]<=Fr(887,1000)<r[1] else ()):log('   hard interval [%.8f,%.8f]: %d boxes, largest E %.5f, F/(f E) <= %.7f, F/f <= %.7f'%(r[0],r[1],r[2],cl(r[5],5),cl(r[4]/r[5],7),cl(r[4],7)))
    return ok,tot
# ------------------------------------------------------------------ 6. V from below, N from above
class PQ:                                       # C^1 piecewise quadratic function with F(0)=0, from its nodal slopes
    def __init__(s,v,sl):
        F=[Fr(0)]
        for i in range(len(v)-1):F.append(F[-1]+(v[i+1]-v[i])*(sl[i]+sl[i+1])/2)
        s.v=[A(a) for a in v];s.F=[A(a) for a in F];s.s=[A(a) for a in sl];s.d=[A((sl[i+1]-sl[i])/(v[i+1]-v[i])) for i in range(len(v)-1)]
    def jet(s,x,I):                             # hulls of F,F',F'' on the ball x, which meets only the segments in I
        i,j=I;h=lambda l:hull([a for a in l]);v=s.v;l=x.lower();r=x.upper()
        d1=s.s[i]+s.d[i]*(x-v[i]) if i==j else h([s.s[i]+s.d[i]*(l-v[i]) if l>v[i] else s.s[i],s.s[j]+s.d[j]*(r-v[j]) if r<v[j+1] else s.s[j+1]]+s.s[i+1:j+1])
        return h([s.F[k]+(x-v[k])*(s.s[k]+s.d[k]*(x-v[k])/2) for k in range(i,j+1)]),d1,h(s.d[i:j+1])
def hull(l):
    a=l[0]
    for b in l[1:]:a=a.union(b)
    return a
def segs(v,vf,x):
    i=max(0,min(len(v)-2,bisect.bisect_right(vf,float(x.lower()))-1))
    while i>0 and not v[i]<x:i-=1
    j=i
    while j<len(v)-2 and not x<v[j+1]:j+=1
    return i,j
def value(S,log,Nt=40,Nr=900,Ne=1500,r0=.03,rmax=1.9):
    ctx.prec=80;t0=time.time();D=Pair(S);v,t,tau,P,U=D.v,D.t,D.tau,D.P,D.U;n=len(v);vb=[A(a) for a in v];vf=[float(a) for a in v];R=(3/(4*PI)).root(3);r_=arb(r0)
    q0=lambda w:2*Phi(R/w)-1-2*R/w*phi(R/w)     # Gaussian average of the ball at its centre
    def qv(r,w):a=(R-r)/w;b=(R+r)/w;return Phi(a)-Phi(-b)-w/r*(phi(a)-phi(b))
    def qs(r,w):a=(R-r)/w;b=(R+r)/w;return ((-a*IS2).erfc()-(b*IS2).erfc())/2-w/r*((-(a*a)/2).exp()-(-(b*b)/2).exp())*IPI
    def rjet(rb,w):q=qs(arb_series([rb,1],3),arb_series([w],3));return q[0],q[1],2*q[2]
    frr=lambda r,f,q:4*PI*(2*f[0]+4*r*f[1]*q[1]+r*r*(f[2]*q[1]*q[1]+f[1]*q[2]))
    need(all(p[0]>0 and p[0]==p[1] for p in P),"K'(0)>0");tot=arb(0);cells=0
    for p in (0,1):                             # H_t=(1-s)GA+s GB on the panel, s=(t-t_p)/h
        h=t[p+1]-t[p];m=[(tau[p+1]*U[p+1][i]-tau[p]*U[p][i])/h for i in range(n)];GA=PQ(v,[a-b for a,b in zip(P[p],m)]);GB=PQ(v,[a-b for a,b in zip(P[p+1],m)]);DK=PQ(v,[b-a for a,b in zip(P[p],P[p+1])])
        for a in range(Nt):
            s0,s1=Fr(a,Nt),Fr(a+1,Nt);sm=A((s0+s1)/2);sb=A(s0).union(A(s1));dt=A(h/Nt);tm=A(t[p]+h*(s0+s1)/2);tb=A(t[p]+h*s0).union(A(t[p]+h*s1));wm=(-tm).exp();wb=(-tb).exp()
            mix=lambda s,x,I:[(1-s)*x1+s*x2 for x1,x2 in zip(GA.jet(x,I),GB.jet(x,I))]
            q=q0(wb).union(qv(r_,wb));tot+=dt*4*PI/3*r_**3*mix(sb,q,segs(vb,vf,q))[0];done=False                     # r<r0, q decreases in r
            for b in range(Nr):
                rl=r_+(arb(rmax)-r_)*b/Nr;rr=r_+(arb(rmax)-r_)*(b+1)/Nr;rm=(rl+rr)/2;rb=rl.union(rr);dr=rr-rl
                if qv(rl,wb)<vb[1]:done=True;break                                                                    # q<=delta from here on: H_t(q)=K_t'(0)q>=0
                q=qv(rm,wm);f=4*PI*rm*rm*mix(sm,q,segs(vb,vf,q))[0]
                Q=rjet(rb,wb);T=qs(arb_series([rb],3),(-arb_series([tb,1],3)).exp());T=(T[0],T[1],2*T[2]);x=Q[0].intersection(T[0]);I=segs(vb,vf,x);g=mix(sb,x,I)
                ftt=4*PI*rb*rb*(2*DK.jet(x,I)[1]/A(h)*T[1]+g[2]*T[1]*T[1]+g[1]*T[2]);tot+=dt*dr*(f+dr*dr/24*frr(rb,g,Q)+dt*dt/24*ftt);cells+=1
            need(done,'radial range')
    def edge(j,tt):                             # int M_j(q) dx, M_j=0 below v_*
        F=PQ(v,[tau[j]*a for a in U[j]]);w=(-A(tt)).exp();q=q0(w).union(qv(r_,w));e=4*PI/3*r_**3*F.jet(q,segs(vb,vf,q))[0]
        for b in range(Ne):
            rl=r_+(arb(rmax)-r_)*b/Ne;rr=r_+(arb(rmax)-r_)*(b+1)/Ne;rm=(rl+rr)/2;rb=rl.union(rr);dr=rr-rl
            if qv(rl,w)<vb[MS]:return e
            q=qv(rm,w);Q=rjet(rb,w);e+=dr*(4*PI*rm*rm*F.jet(q,segs(vb,vf,q))[0]+dr*dr/24*frr(rb,F.jet(Q[0],segs(vb,vf,Q[0])),Q))
        raise Fail('radial range')
    V=tot+edge(2,t[2])-edge(0,t[0]);NN=arb(0);X=arb(12);mom=[]
    for j in range(3):
        a2=A(tau[j])**2;x=acb.integral(lambda z,an:(1+a2*z*z).sqrt(analytic=an)*(-(z*z)/2).exp()*IPI,-X,X).real;mom.append(x+(2*(Phi(-X)+A(tau[j])*phi(X))).union(arb(0)))
    for p in (0,1):
        h=A(t[p+1]-t[p]);g=-(-h).expm1()/h;e=(-A(t[p])).exp();NN+=e*(A(D.W[p])*mom[p]*(1-g)+A(D.W[p+1])*mom[p+1]*(g-(-h).exp()))
    q=V.lower()/NN.upper();fl=lambda x,n:math.floor(x*10**n)/10**n
    log('V >= %.7f (%d cells; the part that is summed is at most %.7f, the dropped tail is positive), N <= %.10f, V/N >= %.7f; %.0f s'%(fl(dn(V),7),cells,-fl(-up(V),7),-fl(-up(NN),10),fl(dn(q),7),time.time()-t0))
    gap=V.lower()-A(GOAL)*NN.upper();ok=gap>0;log('V > (5161/1000) N: %s; V-(5161/1000) N >= %.3e'%(ok,fl(dn(gap),10 if ok else 6)));return ok,V,NN
# ------------------------------------------------------------------ 7. controls (floating point, separate evaluation) and mutation tests
from statistics import NormalDist
_nd=NormalDist()
def fQ(s):return -_nd.inv_cdf(-math.expm1(-s)) if s<.69 else _nd.inv_cdf(math.exp(-s)) if s<700 else -math.sqrt(2*s)
def fphi(q):return math.exp(-q*q/2)/math.sqrt(2*math.pi)
def fPhi(q):return math.erfc(-q/math.sqrt(2))/2
GL=((-.9061798459386640,.2369268850561891),(-.5384693101056831,.4786286704993665),(0.,.5688888888888889),(.5384693101056831,.4786286704993665),(.9061798459386640,.2369268850561891))
def fNHG(sk,w):                                 # N,H,G of the rule S at w by Gauss quadrature in log t, no tables
    N=H=G=0.
    for k,s in enumerate(sk):
        if s<=0:continue
        for a,b in GL:
            t=math.exp((KT0+k)/16+(a+1)/32);q=fQ(t*w);r=fphi(q)/fPhi(q);c=s*b/32*t*math.exp(-t);N+=c*q;H+=c*(q+r);G+=c*r/w
    return N,H,G
def population(rng,v1):                         # random masses of the small cells: at most v1 each, sum 1-v1; always terminates
    u=1-v1;cap=min(v1,u);rem=u;m=[]
    for _ in range(rng.randint(0,6)):
        a=min(cap,rem)*math.exp(-rng.expovariate(.8));r=rng.randint(1,max(1,min(6,int(rem/a))));m+=[a]*r;rem-=a*r
        if rem<=1e-9*u:break
    n=max(1,math.ceil(rem/cap-1e-12)) if rem>1e-9*u else 0
    if n:n+=rng.randrange(3);m+=[rem/n]*n
    s=sum(m);return [a*u/s for a in m]
def leaves(I,tk):                               # all boxes of an interval with their rule and multipliers
    st=[(*I.A,*I.L)];t=iter(tk)
    while st:
        A1,A2,L1,L2=st.pop();o=next(t)
        if o=='=':yield int(next(t)),(A1,A2,L1,L2,float(next(t)),float(next(t)))
        else:y=float(next(t));st+=[(y,A2,L1,L2),(A1,y,L1,L2)] if o=='A' else [(A1,A2,y,L2),(A1,A2,L1,y)]
def control(a):                                 # one interval: g at random points, and F of random partitions, against the certified bound of the box
    import random
    S,j,x,seed,npt,npop,nsim=a;rng=random.Random(seed);T=tables();ctx.prec=64;D=Pair(S);N=Node(D,j);va,vb,rl,tk=parse(x);va,vb=endpoint(D,va),endpoint(D,vb);i1=bisect.bisect_right(D.v,va)-1;I=Interval(T,N,va,vb,i1);lv=list(leaves(I,tk))
    f=math.sqrt(2)*float(D.W[j]);vf=[float(z) for z in D.v];gp=[];gF=[];txt=[]
    def kx(a):i=min(len(vf)-2,bisect.bisect_right(vf,a)-1);c=N.seg[i];return float(c[0]+c[1]*F2(a)+c[2]*F2(a)**2)/f,float(c[3]+c[4]*F2(a))
    RS,RE,RH,RG=rules(T,[(p,q,(1-va,1-vb)) for p,q in rl]);R=[I.rule(*[Z[2*r:2*r+2] for Z in (RS,RE,RH,RG)]) for r in range(len(rl))]
    def mix(r,th):return [(1-th)*float(a)+th*float(b) for a,b in zip(*RS[2*r:2*r+2])],(1-th)*float(RE[2*r])+th*float(RE[2*r+1])
    for q in range(npt):
        r,box=lv[rng.randrange(len(lv))];b,_=I.leaf(R[r],*box);A1,A2,L1,L2,yA,yL=box;th=rng.choice((0.,1.,rng.random(),rng.random()));v1=float(va)+th*float(vb-va);u=1-v1;cap=min(v1,u)
        v=min(cap,vf[1])*math.exp(rng.random()*math.log(cap/vf[1])) if rng.random()<.3 else cap*math.exp(-3*rng.random()**2);AA,La=rng.choice((A1,A2,rng.uniform(A1,A2))),rng.choice((L1,L2,rng.uniform(L1,L2)))
        k1,x1=kx(v1);k,y=kx(v);sk,E=mix(r,th);n,h,g=fNHG(sk,v/u);c=2/(1+math.sqrt(1-2*La))
        val=k1-E*(1-c*x1*(x1-AA))+u*k/v-n+yA*(AA-y)+yL*(La-x1*x1-u*y*y/v)+c*y*((y-x1)*h+(x1-AA)*g);need(val<=b+1e-9,'control: g exceeds the certified bound');gp.append((b-val)/E)
    for q in range(npop):
        th=rng.random();v1=float(va)+th*float(vb-va);u=1-v1;m=population(rng,v1);k1,x1=kx(v1);kk=[kx(a) for a in m];w=[a/u for a in m];AA=sum(a*b[1] for a,b in zip(w,kk));La=x1*x1+sum(b[1]**2 for b in kk);c=2/(1+math.sqrt(1-2*La))
        e=1e-12;need(abs(v1+sum(m)-1)<1e-12 and max(m)<=v1*(1+1e-9),'population');hit=[l for l in lv if l[1][0]-e<=AA<=l[1][1]+e and l[1][2]-e<=La<=l[1][3]+e];need(len(hit)>0,'population in no box')
        r,box=hit[0];b,_=I.leaf(R[r],*box);sk,E=mix(r,th);nhg=[fNHG(sk,a) for a in w];B=E*(1-c*x1*(x1-AA))+sum(a*(n-c*z[1]*((z[1]-x1)*h+(x1-AA)*g)) for a,z,(n,h,g) in zip(w,kk,nhg))
        F=k1+sum(z[0] for z in kk)-B;need(F<=b+1e-9,'control: a partition exceeds the certified bound');gF.append((-F/E,len(m)+1))
        if q<nsim:                              # simulate the label: masses and B
            n=len(m);ns=200000;cnt=[0]*(n+1);s1=s2=0.;xs=[x1]+[z[1] for z in kk];dr=[[-99.]*rl[r][e][0]+[a/256 for a in rl[r][e][2]] for e in (0,1)]
            for e in (0,1):dr[e][rl[r][e][1]]=_nd.inv_cdf(float(RS[2*r+e][rl[r][e][1]]))
            for _ in range(ns):
                g=[rng.gauss(0,1) for _ in range(n+1)];z=[-math.log(fPhi(a))/b_ if a<0 else -math.log1p(-fPhi(-a))/b_ for a,b_ in zip(g[1:],w)];i=min(range(n),key=z.__getitem__)
                k=math.floor(16*math.log(z[i]))-KT0;d=dr[rng.random()<th][k] if 0<=k<NK else -99.;l=i+1 if g[0]<=d else 0
                cnt[l]+=1;y=g[l]-c*xs[l]*sum(a*b_ for a,b_ in zip(xs,g));s1+=y;s2+=y*y
            mean=s1/ns;sd=math.sqrt((s2/ns-mean**2)/ns);z=[(a/ns-p)/math.sqrt(p*(1-p)/ns) for a,p in zip(cnt,[v1]+m) if p*ns>25];need(abs(mean-B)<5*sd and max(map(abs,z))<5,'control: simulation')
            txt.append('label simulated, node %d, v_1=%.4f, %d cells: B=%.5f by the formula, %.5f(%.5f) simulated; largest |z| of %d masses %.1f'%(j,v1,n+1,B,mean,sd,len(z),max(map(abs,z))))
    return gp,gF,txt
def controls(S,H,log,pool,n=180,seed=31):
    import random
    rng=random.Random(seed);D=Pair(S);near=lambda j,a:min(H[j],key=lambda l:abs(float(endpoint(D,l[0].split()[1]))-a))
    job=[(S,j,near(j,a),seed+k,60,6,1) for k,(j,a) in enumerate(((1,.4675),(0,.886),(1,.3),(0,.08),(2,.6)))]
    for k in range(n):j=k%3;job.append((S,j,H[j][rng.randrange(len(H[j]))],1000+k,30,3,0))
    out=list(pool.imap(control,job));gp=[a for o in out for a in o[0]];gF=[a for o in out for a in o[1]]
    for o in out:
        for t in o[2]:log('  '+t)
    log('controls: %d random points of g and %d random partitions with %d to %d cells in %d intervals, separate quadrature: none above the certified bound of its box'%(len(gp),len(gF),min(a[1] for a in gF),max(a[1] for a in gF),len(job)))
    log('  least (bound-g)/(f E) %.1e, median %.1e; least -F/(f E) %.1e'%(min(gp),sorted(gp)[len(gp)//2],min(gF)[0]));return True
def plane(S):                                   # two half spaces at every offset a: least relative slack of the node inequality (1) itself, exact geometry
    D=Pair(S);out=[]
    for j in range(3):
        vf=[float(z) for z in D.v];K=[float(z) for z in D.K[j]];P=[float(z) for z in D.P[j]];U=[float(z) for z in D.U[j]];W,tau=float(D.W[j]),float(D.tau[j])
        def KU(a):i=min(len(vf)-2,bisect.bisect_right(vf,a)-1);h=vf[i+1]-vf[i];y=a-vf[i];return K[i]+y*P[i]+y*y*(P[i+1]-P[i])/(2*h),U[i]+y*(U[i+1]-U[i])/h
        w=9.
        for q in range(2001):a=q*5.1/2000;(k1,u1),(k2,u2)=KU(fPhi(a)),KU(fPhi(-a));r=2*W*math.sqrt(1+(tau*a)**2)*fphi(a);w=min(w,1-(k1+k2+tau*a*fphi(a)*(u1-u2))/r)
        out.append(w)
    return out
def mutate(S,**k):
    Z=json.loads(json.dumps(S))
    if 'W' in k:Z['W']=[str(Fr(a)*k['W']) for a in Z['W']]
    if 'K' in k:Z['P']=[[str(Fr(a)*k['K']) for a in p] for p in Z['P']]
    if 'P' in k:
        j,a,b,f=k['P'];Z['P'][j]=[str(Fr(p)*(f if a<=i<=b else 1)) for i,p in enumerate(Z['P'][j])]
    return Z
def mutations(S,H,log,pool):
    good=True;p,q=plane(S),plane(mutate(S,W=Fr(995,1000)));t=lambda l:', '.join('%+.5f'%a for a in l)
    log('two half spaces, all offsets, least relative slack of (1): '+t(p)+'; with every W times .995: '+t(q)+' (a false statement, which the checker has to reject)');good&=min(p)>0>max(q)
    def expect(name,f):
        nonlocal good
        msgs=[]
        try:ok=f(lambda *a:msgs.append(' '.join(map(str,a))))
        except Fail as x:ok=False;msgs.append('Fail: '+str(x))
        good&=not ok;log('mutation: %s: %s'%(name,'NOT DETECTED' if ok else 'rejected')+(' | '+' | '.join(m.strip()[:170] for m in msgs[:4]) if msgs else ''))
    for j in range(3):expect('every W times .995, node %d'%j,lambda l:cover(mutate(S,W=Fr(995,1000)),H,[j],l,pool)[0])
    expect("K_1' times 1.003 on the mass nodes 17 to 25",lambda l:cover(mutate(S,P=(1,17,25,Fr(1003,1000))),H,[1],l,pool)[0])
    expect("K_0' times 1.003 on the mass nodes 17 to 25",lambda l:cover(mutate(S,P=(0,17,25,Fr(1003,1000))),H,[0],l,pool)[0])
    expect('W times 1.0004 in V/N',lambda l:value(mutate(S,W=Fr(10004,10000)),l)[0])
    expect('W times 1.0001 in V/N (still above 5.16)',lambda l:value(mutate(S,W=Fr(10001,10000)),l)[0])
    k=next(i for i,x in enumerate(H[1]) if len(x[-1].split())>12);x=H[1][k]
    expect('one interval of v_1 removed',lambda l:cover(S,{1:H[1][:k]+H[1][k+1:]},[1],l,pool)[0])
    one=lambda y:(lambda l:cover(S,{1:[y]},[1],l,None,part=lambda j,h:True)[0])
    if not one(x)(lambda *a:None):good=False;log('the unchanged interval fails')
    expect('one box removed',one(x[:-1]+[' '.join(x[-1].split()[:-4])]))
    a=x[1].split();expect('one rule shifted by 1/8',one([x[0],' '.join(a[:3]+[str(int(a[3])+32)]+a[4:])]+x[2:]))
    a=x[0].split();expect('interval of v_1 widened threefold',one([' '.join([a[0],a[1],repr(3*float(endpoint(Pair(S),a[2]))-2*float(endpoint(Pair(S),a[1]))),a[3]])]+x[1:]))
    return good
# ------------------------------------------------------------------ 8. main
def margin(S,H,log,pool,e=Fr(1,500000)):          # the same rules and boxes with every K_j times 1+e.  Not needed for the statement; it measures its margin
    Z=mutate(S,K=1+e);T=tables();ctx.prec=64;D=Pair(Z);n='K times %.6f: '%float(1+e);l=[small(T,Node(D,j),log) for j in range(3)];log(n+'all masses <= v_*: K/(f v)-N <= '+', '.join('%.4f'%cl(a,4) for a in l))
    ok,_=cover(Z,H,(0,1,2),lambda *a:log(n+' '.join(map(str,a)).strip()),pool);log(('margin: sum K(v_i) < f B/%.6f for every population with v_1 <= 1-5e-7' if ok else 'margin %.6f: FAILED')%float(1+e));return ok
def main():
    a=sys.argv[1:];k=0
    while k<len(a):need(a[k]=='--more' or a[k] in ('--only','--threads','--hints') and k+1<len(a),'unknown option or missing value: '+a[k]);k+=1 if a[k]=='--more' else 2
    opt=lambda n,d:a[a.index(n)+1] if n in a else d;only=opt('--only','all');need(only in PARTS,'unknown part: '+only);th=int(opt('--threads','6'));need(1<=th<=6 or '--more' in a,'at most 6 threads');t0=time.time();log=lambda *x:print(*x,flush=True)
    raw=open(PAIR,'rb').read();need(hashlib.sha256(raw).hexdigest()==SHA,'the pair file has changed');S=json.loads(raw);H=readhints(opt('--hints',HINTS));D=Pair(S);ok=True
    log('035 certificate; pair sha256 %s; hints sha256 %s; checker sha256 %s; python-flint %s (FLINT %s), Python %s'%(SHA[:16],hashlib.sha256(open(opt('--hints',HINTS),'rb').read()).hexdigest()[:16],hashlib.sha256(open(os.path.abspath(__file__),'rb').read()).hexdigest()[:16],flint.__version__,flint.__FLINT_VERSION__,sys.version.split()[0]))
    side(D,log);T=tables(log);ctx.prec=64
    with Pool(th) as pool:
        if only in ('all','cover'):
            for j in range(3):log('node %d: all masses <= v_*=%.7f: K/(f v)-N <= %.4f < 0'%(j,float(D.v[MS]),cl(small(T,Node(D,j),log),4)))
            c,tot=cover(S,H,(0,1,2),log,pool);ok&=c;log('cover of all three nodes: %s; %d intervals of v_1, %d boxes, %d corner values'%(('complete' if c else 'FAILED',)+tuple(tot)))
        if only in ('all','margin'):ok&=margin(S,H,log,pool)
        if only in ('all','value'):vo,V,NN=value(S,log);ok&=vo
        if only in ('all','controls'):ok&=controls(S,H,log,pool)
        if only in ('all','mutations'):ok&=mutations(S,H,log,pool)
    if ok and only=='all':log('With Parts I to III of 035-proof.md: S >= 5161/1000 = 5.161')
    log(('ALL CHECKS PASSED' if ok else 'CHECK FAILED')+' (%s); %.0f s'%(only,time.time()-t0));return 0 if ok else 1
if __name__=='__main__':sys.exit(main())
