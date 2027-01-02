from flint import arb as A, arb_poly as P, arb_series as Series, ctx
from math import comb,factorial
import numpy as np,hashlib
ctx.prec=192
N=25
ctx.cap=N+3
path='certificate-069/END_eps0.8.npz'
assert hashlib.sha256(open(path,'rb').read()).hexdigest()=='a36f38aefd47ac0833a23b95d59f72516c2b8b7b84e98accb6760d0a07246daf'
z=dict(np.load(path))
K=A('3.8317059702075123156144358863081607665645452742878', '1e-48')
assert K.lower().bessel_j(1)>0>K.upper().bessel_j(1)
assert K.contains(K.lower()) and K.contains(K.upper())
J=K.bessel_j(0)
assert J < -0.4 and K<4 and A.pi()>3
T=2*(1-J)
ui,uo,ug=(z[n].tolist() for n in ['ui','uo','ug'])
assert z['ie']==11 and ui[0]==0 and ui[-1]==uo[0]==ug[-1]==1 and ug[0]==ui[11]
assert all(all(x<y for x,y in zip(U,U[1:])) for U in [ui,uo,ug])
assert set(ui[11:])<=set(ug) and (len(ui),len(uo),len(ug))==(16,13,9)
RE=K*ui[11];R0=K*uo[-1]
assert RE<3.125
def scalar(n): return A(float(z[n]))
data={};grid={}; changes=[]
def put(n,i,j,x):
    changes.append(abs(x-data[n][i][j]))
    assert changes[-1]<A('1e-14'),(n,i,j,changes[-1])
    data[n][i][j]=x
def add(n,U,y):
    assert y.shape==(len(U)-1,4)
    data[n]=[[A(float(a)) for a in row] for row in y];grid[n]=U
    for i in range(1,len(y)): put(n,i,0,data[n][i-1][-1])
for tag,U in [('I',ui),('O',uo)]:
    for n,y in zip(z[tag+'_names'],z[tag],strict=True): add(n,U,y)
add('GI',ug,z['GI']);add('GO',uo,z['GO'])
def get(n,i=0):return data[n][i][i]
def slope(n,i,dx):
    u=grid[n];j=1 if i==0 else -2
    put(n,i,j,get(n,i)+K*(A(u[i+1 if not i else -2])-u[i])*dx/3)
def setend(i,**kw):
    for n,x in kw.items():put(n,i,i,A(x))
om0=T*T*get('i_a00')-3
C=get('pi_b0')-get('pi_a01')
setend(0,i_om=(1+om0)/K,i_b0=(om0+2)/T)
slope('i_om',0,(1+om0)/K**2)
for n in ['i_a00','i_b0','i_a22']:slope(n,0,0)
S=K**4*get('i_s0',-1)+K**2/T**2
g=get('i_om',-1);a=2/K-3*g;B=get('i_b0',-1)
setend(-1,i_n3=-g/K**2,i_o2=-B/K**2,i_n2=0,i_a22=a/K,pi_om=-1,pi_b0=B,pi_a22=a/K,pi_b1=-a/(2*K),pi_a11=0,pi_a01=S/2)
slope('pi_om',-1,-g)
setend(0,o_s0=S,o_s2=1,o_om=-1,po_om=-1)
slope('o_s2',0,0)
eta=3*(data['o_om'][0][1]+1)/(K*(A(uo[1])-1))
slope('po_om',0,eta)
B=get('o_b0')
setend(0,o_n3=0,o_n2=0,o_a00=K*get('i_a00',-1),po_a00=C/K+K*get('pi_a00',-1),o_a01=S/2,po_a01=S/2,o_o1=-S/2,o_a11=0,po_a11=0,po_b0=B,o_o2=-B,o_a22=a,po_a22=a,o_b1=-a/2,po_b1=-a/2,o_o3=a/2-eta/2,GO=get('GI',-1))
slope('o_n3',0,-eta)
setend(-1,o_s0=scalar('tau'),o_s2=scalar('Kinf'),o_om=scalar('ome'),po_om=scalar('omo'),GO=0)
for pr,c in [('o_',scalar('c1e')),('po_',scalar('c1o'))]:
    for n in ['a00','a11','a22','b1','a01','b0']:put(pr+n,-1,-1,c/2 if n in ['a01','b0'] else A(0))
slope('GO',-1,0)
print('END',float(RE),float(R0),'max correction',max(map(float,changes)))
# Laurent models x^l P(x); variable last coefficients include all tails for |x|<=1.
unit=A(0,1)
def trim(p):
    if p.degree()>N:
        b=p.right_shift(N)(unit);p=p.truncate(N);p[N]=b
    return p
class L:
    def __init__(self,p,l=0):
        self.p=trim(p if isinstance(p,P) else P([p]));self.l=l
    def __neg__(self):return L(-self.p,self.l)
    def __add__(self,b):
        if not isinstance(b,L): b=L(b)
        m=min(self.l,b.l)
        return L(self.p.left_shift(self.l-m)+b.p.left_shift(b.l-m),m)
    __radd__=__add__
    def __sub__(self,b):return self+(-b)
    def __rsub__(self,b):return -self+b
    def __mul__(self,b):
        if isinstance(b,L):return L(self.p*b.p,self.l+b.l)
        return L(self.p*b,self.l)
    __rmul__=__mul__
    def __pow__(self,n):return L(self.p**n,self.l*n)
    def __truediv__(self,b):
        if isinstance(b,L):return self*b.inv()
        return self*(1/A(b))
    def inv(self):
        p=self.p
        den=p(dom)
        assert not den.contains(0),(self.l,den)
        q=P(Series(p.coeffs(),prec=N).inv().coeffs())
        # coefficients below N are formal series balls; remainder obtained
        # from exact coefficientwise cancellation in 1-p*q through N-1.
        q[N]=(1-p*q).right_shift(N)(dom)/den
        return L(q,-self.l)
    def shift(self,j):
        # only used with algebraically known vanishing orders
        if j<=self.l:return L(self.p.left_shift(self.l-j),j)
        assert all(0 in self.p[i] for i in range(j-self.l)),(j,self.l,self.p[0])
        return L(self.p.right_shift(j-self.l),j)
    def poly(self):return self.shift(0).p
def bessel(n,center,h):
    # (d/dr)^m J_n = 2^-m sum (-1)^j binom(m,j) J_(n-m+2j)
    vals=[center.bessel_j(i) for i in range(N+2)]
    def val(i):return vals[abs(i)]*(-1 if i<0 and i%2 else 1)
    co=[sum((-1)**j*comb(m,j)*val(n-m+2*j) for j in range(m+1))*(h/2)**m/factorial(m) for m in range(N)]
    return L(P(co+[unit*h**N/factorial(N)]))
def field(n):
    u=grid[n];i=sum(j<=left for j in u)-1
    assert u[i]<=left<right<=u[i+1]
    c,d,e,f=data[n][i];H=K*(A(u[i+1])-u[i])
    y=(r-K*u[i])/H
    p=P([c,3*(d-c),3*(c-2*d+e),f-3*e+3*d-c])
    return L(p(y.poly())),L(p.derivative()(y.poly()))/H

def setup(l,h,far=False):
    global left,right,r,ir,dom,zero,atK,atR,inner,sg,rv
    left,right=l,h
    inner=h<=1;zero=l==0;atK=h==1 or l==1;atR=h==uo[-1] and not far
    if zero or atK or atR:
        dom=A('0.5','0.5')
        sg=1 if zero or l==1 else -1
        center=K*(l if sg==1 else h)
        step=K*(A(h)-l)*sg
    else:
        dom=unit;center=K*(A(h)+l)/2;step=K*(A(h)-l)/2
    r=L(P([center,step])).shift(int(zero))
    ir=r.inv()
    if far:ir=L(0)
    rv=ir**2 if not far else L(1/R0**2)
    if inner:
        j0=bessel(0,center,step)
        j1=bessel(1,center,step).shift(int(zero or atK))
        inv=j1.inv()
        t=(j0-J).shift(2 if atK else 0)*inv
        w=ir-j0*inv
        if atK:assert j0.poly()(dom)<0
        tp=w*t-1;wp=w*w-w*ir+1-rv
        d=K-r
        e=RE-r if h<=ui[11] else L(0)
        x,xp=field('i_s0');y,yp=field('i_s1');z,zp=field('i_s3')
        s0=r**4*x+r**2/T**2;ds0=4*r**3*x+r**4*xp+2*r/T**2
        s1=r**3*e**2*y;ds1=(3*r**2*e**2-2*r**3*e)*y+r**3*e**2*yp
        s2=1+2*t*s1-t*t*s0;ds2=2*tp*(s1-t*s0)+2*t*ds1-t*t*ds0
        s3=s2+r**2*e**2*z;ds3=ds2+(2*r*e**2-2*r**2*e)*z+r**2*e**2*zp
        o2=r**2*field('i_o2')[0];n2=r**3*field('i_n2')[0];n3=r**2*d*field('i_n3')[0]
        o1=tp*s0+(t*ds0-ds1)/2;o3=(s2+s3-t*s1)*ir/2+t*o2+w*(n3-t*n2)
        om,omp=field('i_om');O=d*om-1;Op=d*omp-om
        a0,ap=field('i_a00');a2,aq=field('i_a22');B=field('i_b0')[0]
        H=r*a0;Hp=a0+r*ap;G=r*a2;Gp=a2+r*aq
        D=t*H+w*(t*s0-s1);Dp=tp*H+t*Hp+wp*(t*s0-s1)+w*(tp*s0+t*ds0-ds1)
        E=2*t*D-t*t*H-(1+O)*ir
        Ep=2*tp*(D-t*H)+2*t*Dp-t*t*Hp-Op*ir+(1+O)*rv
        I=w*(1+O)-ir+t*B-Op/2
        even=(H,Hp,D,Dp,E,Ep,G,Gp,B,I,O,Op)
        def radial(n):
            x,y=field('pi_'+n);return r*x,x+r*y
        H,Hp=radial('a00')
        odd=(H+C*ir,Hp-C*rv,*field('pi_a01'),*radial('a11'),*radial('a22'),field('pi_b0')[0],radial('b1')[0],*field('pi_om'))
    else:
        def f(n):return (L(get(n,-1)),L(0)) if far else field(n)
        s0,ds0=f('o_s0');s2,ds2=f('o_s2');s1=ds1=L(0);s3,ds3=s2,ds2
        o1,o2,o3,n2,n3=[f('o_'+n)[0] for n in ['o1','o2','o3','n2','n3']]
        def flux(p):
            return (*f(p+'a00'),*f(p+'a01'),*f(p+'a11'),*f(p+'a22'),f(p+'b0')[0],f(p+'b1')[0],*f(p+'om'))
        even,odd=flux('o_'),flux('po_')
    def matrices(flux):
        H,Hp,D,Dp,E,Ep,G,Gp,B,I,O,Op=flux
        # triangular entries, off-diagonals are half coefficients
        m=[[s0*(1-rv)+Hp+H*ir,H+Dp+(D-B)*ir+s1*(1-rv),D,B,ds0/2,ds1/2-o1,s1*ir/2-o2],
           [s2*(1-rv)-1+2*D+Ep+(E-2*I)*ir,E,I+Op/2,ds1/2+s0+o1,ds2/2+s1,(s2-s3)*ir/2-o3],
           [L(1),1+O,s1,s2,L(0)],[L(1),L(0),L(0),s3],[s0,s1,n2],[s2,n3],[s3]]
        n=[[s3*(1-rv)-1+2*B+Gp+(G+2*I)*ir,G+I-Op/2,ds3/2,s0+s1*ir/2+o2,s1+(s2-s3)*ir/2+o3],
           [-2*O,s3,s1,s2],[s3,-n2,-n3],[s0,s1],[s2]]
        return m,n
    out={}
    for key,flux in [('e',even),('o',odd)]:
        for j,tri in enumerate(matrices(flux)):
            size=len(tri)
            mat=[[tri[min(i,b)][abs(i-b)] for b in range(size)] for i in range(size)]
            cols=[[(i,1)] for i in range(size)]
            power=[0]*size
            if zero:power[-3:]=[1,1,1]
            if atK:
                if j==0:
                    cols[2].append((5,-1));cols[3].append((6,-1));power[2]=power[3]=1
                else:cols[1].extend([(2,-1),(4,-1)]);power[1]=1
            # omit p in interior, v at 0, a-beta near k
            omit=(0 if zero else 2 if atK else 1) if inner and key=='e' and not j else -1
            ids=[i for i in range(size) if i!=omit]
            def entry(i,b):
                q=sum(mat[u][v]*g*h for u,g in cols[i] for v,h in cols[b])
                return L(q.p,q.l-power[i]-power[b]).poly()
            out[key+str(size)]=[[entry(i,b) for b in ids] for i in ids]
    def div(x,n=1):return L(x.p,x.l-n).poly()
    out['S']=[[div(s0,2*zero),div(s1,2*zero)],[div(s1,2*zero),div(s2,2*zero)]]
    out['s3']=[[div(s3,2*zero)]]
    if left>=ui[11] and not far:
        W,Wp=field('GI' if inner else 'GO')
        maxs=1-(ir*RE)**2
        H,Hp,D,Dp,E,Ep,G,Gp,B,I,O,Op=odd
        out['C5']=[[div(-E,int(atK or atR))],[div(-E+maxs*(E-G-2*I),int(atK or atR))]]
        H,Hp,D,Dp,E,Ep,G,Gp,B,I,O,Op=even
        A0=-G;A1=A0+maxs*(G-E+2*I);B0=-H+W*ir;B1=B0+maxs*(Wp-2*W*ir)
        cross=maxs*(B-D+W)**2
        out['C6']=[[div(q,int(atR))] for q in [A0,A1,B0,B1]]+[[div(q,2*atR)] for q in [A0*B0,(A0*B1+A1*B0-cross)/2,A1*B1-cross]]
    return out

def positive(mat):
    a=[row[:] for row in mat]
    for i,row in enumerate(a):
        if not row[i]>0:return False
        for j in range(i+1,len(a)):
            f=row[j]/row[i]
            for b in range(j,len(a)):
                a[j][b]-=f*row[b]
    return True
def bern(p,n,x,h):
    q=p(P([x,h]))
    # b_j=sum_{i<=j} q_i (n-i)! j!/((j-i)! n!)
    a=P([v*factorial(n-i) for i,v in enumerate(q.coeffs())])
    b=a*factpoly
    return [b[j]*factorial(j)/factorial(n) for j in range(n+1)]
factpoly=P([A(1)/factorial(i) for i in range(70)])
counts={};splits={}
def certify(name,mat,x,h,depth=0):
    n=max(0,max(p.degree() for row in mat for p in row))
    assert n<70
    m=[[bern(p,n,x,h) for p in row] for row in mat]
    for j in range(n+1):
        v=[[q[j] for q in row] for row in m]
        if name in ('C5','C6'):ok=all(row[0]>0 for row in v)
        else:ok=positive(v)
        if not ok:
            if depth>=10:
                print('inconclusive',name,left,right,float(x),float(h),j,[[float(z) for z in row] for row in v])
                raise ArithmeticError(name)
            splits[name]=splits.get(name,0)+1
            certify(name,mat,x,h/2,depth+1)
            certify(name,mat,x+h/2,h/2,depth+1)
            return
    counts[name]=counts.get(name,0)+n+1
def run(l,h,depth=0):
    try:
        mats=setup(l,h)
        for n,m in mats.items():
            certify(n,m,A(0) if zero or atK or atR else A(-1),A(1) if zero or atK or atR else A(2))
    except (ArithmeticError,AssertionError):
        if depth>=7:raise
        mid=(l+h)/2
        run(l,mid,depth+1);run(mid,h,depth+1)
        return
    covers.append((l,h))
if __name__=='__main__':
    covers=[]
    cuts=sorted(set(ui+ug+uo))
    for l,h in zip(cuts,cuts[1:]):
        # split for low remainders, avoiding small denominators
        w=[l+(h-l)*i/4 for i in range(4)]+[h]
        for x,y in zip(w,w[1:]):run(x,y)
    assert covers[0][0]==0 and covers[-1][1]==uo[-1] and all(a[1]==b[0] for a,b in zip(covers,covers[1:]))
    for n,m in setup(uo[-1],2,True).items():certify(n,m,A(-1),A(2))
    print('closed pieces',len(covers),'first,last',covers[0],covers[-1],'k', [x for x in covers if 1 in x])
    print('controls incl far',counts,'splits',splits)


