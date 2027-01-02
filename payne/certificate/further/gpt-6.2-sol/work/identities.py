"""Symbolic checks of fluxes, changes of variables and disk null vectors."""
import sympy as s
import numpy as np
from slabs import KAPPA, TRI, lifted


def zero(expr):
    assert s.simplify(expr)==0, expr


# Obtain the flux derivatives by differentiation of an arbitrary cubic jet.
x,y=s.symbols("x y", real=True)
v,p,q,a,b,c,f,g,h,i=s.symbols("v p q a b c f g h i")
jet=v+p*x+q*y+(a*x*x+2*b*x*y+c*y*y)/2+(f*x**3+3*g*x*x*y+3*h*x*y*y+i*y**3)/6
grad=s.Matrix([jet.diff(x),jet.diff(y)])
H=s.hessian(jet,(x,y))
om,omx,omy=s.symbols("om omx omy")
cof=s.Matrix([[H[1,1],-H[0,1]],[-H[1,0],H[0,0]]])
flux=(om+omx*x+omy*y)*cof*grad
dv=(flux[0].diff(x)+flux[1].diff(y)).subs({x:0,y:0})
zero(dv-2*om*(a*c-b*b)-omx*(p*c-q*b)+omy*(p*b-q*a))
A,Ax,Ay=(s.Matrix(3,3,s.symbols(tag+":9")) for tag in ("A","Ax","Ay"))
Y=s.Matrix([jet,*grad])
for z,D in [(x,Ax),(y,Ay)]:
    T=Y.subs({x:0,y:0})
    M=A+z*D
    zero((Y.T*M*Y)[0].diff(z).subs({x:0,y:0})-(T.T*D*T+T.T*(A+A.T)*Y.diff(z).subs({x:0,y:0}))[0])

# The tensor expression is evaluated in a moving polar frame.
r=s.symbols("r",positive=True)
pr,qr,pt,qt=a,b,b+q/r,c-p/r
u=s.Matrix([v,p,q])
ur=s.Matrix([p,pr,qr])
ut=s.Matrix([q,pt,qt])
s0,s1,s2,s3,d0,d1,d2,d3=s.symbols("s0 s1 s2 s3 d0 d1 d2 d3")
S=s.Matrix([[s0,s1,0],[s1,s2,0],[0,0,s3]])
Sr=S.subs(dict(zip((s0,s1,s2,s3),(d0,d1,d2,d3))))
wr,wt=s.symbols("wr wt")
alpha,beta,kappa=wr*v,wr*p,wr*q
mu,nu,tau=wt*v,wt*p,wt*q
printed=alpha*(d0*v+(d1+2*s0)*p+2*s1*a)+beta*(d1*v+(d2+2*s1)*p+2*s2*a)+kappa*(d3*q+2*s3*b)
printed+=mu*((2*s0+s1/r)*q+2*s1*b)+nu*((2*s1+(s2-s3)/r)*q+2*s2*b)+tau*(s1*v/r+(s2-s3)*p/r+2*s3*c)
zero(printed-wr*(u.T*Sr*u+2*u.T*S*ur)[0]-2*wt*(u.T*S*ut)[0])
a00,a01,a11,a22,b0,b1,dx00,dx01,dx11,dx22=s.symbols("a00 a01 a11 a22 b0 b1 dx00 dx01 dx11 dx22")
R=s.Matrix([[a00,a01,0],[a01,a11,0],[0,0,a22]])
Rr=R.subs(dict(zip((a00,a01,a11,a22),(dx00,dx01,dx11,dx22))))
A_theta=s.Matrix([[0,0,b0],[0,0,b1],[b0,b1,0]])
radial_flux=(u.T*R*u)[0]
polar_div=(u.T*Rr*u+2*u.T*R*ur+u.T*R*u/r+2*u.T*A_theta*ut)[0]+2*om*(a*c-b*b)+omx*(c*p-b*q)
printed=(dx00+a00/r)*v*v+2*(a00+dx01+(a01-b0)/r)*v*p+2*a01*v*a+2*b0*v*c
printed+=(2*a01+dx11+(a11-2*b1)/r)*p*p+2*a11*p*a+(2*b1+omx)*p*c
printed+=(2*b0+dx22+(a22+2*b1)/r)*q*q+(2*(a22+b1)-omx)*q*b+2*om*(a*c-b*b)
zero(polar_div-printed)

# The even and odd traces and the derivative of the tangential correction.
C,U,z=s.symbols("C U z",real=True)
even=(C*radial_flux+U*(u.T*A_theta*u)[0]).subs({p:U*z,q:-C*z})
zero(even-C*(a00*v*v+2*U*(a01-b0)*v*z+(U**2*(a11-2*b1)+C**2*a22)*z*z))
odd=(C*radial_flux+U*(u.T*A_theta*u)[0]).subs({v:0,p:C*z,q:U*z})
zero(odd-C*z*z*(C**2*a11+U**2*(a22+2*b1)))
d,T=s.symbols("d T",real=True)
rr=s.sqrt(d*d+T*T)
G=s.Function("G")
zero(s.diff(d*T/rr**2*G(rr),T)-d/rr*(G(rr)/rr+T*T/rr**2*(s.Subs(s.diff(G(r),r),r,rr)-2*G(rr)/rr)).doit())

# The 7x7 even-sector kernel checked as an exact quadratic-form identity.
t,w,o1,o2,o3,n2,n3,be,al,ta=s.symbols("t w o1 o2 o3 n2 n3 be al ta")
tt=w*t-1
ww=w*w-w/r+1-1/r**2
A01=t*a00+w*(t*s0-s1)
A11=2*t*A01-t*t*a00-(1+om)/r
B1=w*(1+om)-1/r+t*b0-omx/2
S2=1+2*t*s1-t*t*s0
O1=tt*s0+(t*d0-d1)/2
O3=(S2+s3-t*s1)/(2*r)+t*o2+w*(n3-t*n2)
def derivative(P):
    rules={t:tt,w:ww,s0:d0,s1:d1,a00:dx00,om:omx,r:1}
    return sum(P.diff(f)*df for f,df in rules.items())
sig=s0*v*v+2*s1*v*p+s2*p*p
sigma_w=s0*(al*al)+2*s1*al*be+s2*be*be+s3*ta*ta
cross=al*(d0*v+(d1+2*s0)*p+2*s1*a)+be*(d1*v+(d2+2*s1)*p+2*s2*a)
cross+=ta*(s1*v/r+(s2-s3)*p/r+2*s3*c)
mult=2*o1*(al*p-be*v)-2*o2*v*ta-2*o3*p*ta+2*n2*al*ta+2*n3*be*ta
F=(a+c)**2-p*p+(1-1/r**2)*sig+sigma_w+cross+mult+printed.subs({b:0,q:0})
variables=(v,p,a,c,al,be,ta)
N=(t,-1,w,-1/r,w*t,-w,0)
rules={a01:A01,a11:A11,b1:B1,s2:S2,o1:O1,o3:O3,
       dx01:derivative(A01),dx11:derivative(A11),d2:derivative(S2)}
for x in variables:
    zero(F.diff(x).subs(dict(zip(variables,N)),simultaneous=True).subs(rules,simultaneous=True))
print("Symbolic checks passed: Cartesian divergence, polar D4 derivatives and divergence, both wall fluxes, wall correction, exact even kernel.")


def tensor(values):
    M=np.empty((3,3))
    for (i,j),value in zip(TRI,values):
        M[i,j]=M[j,i]=value
    return M


rng=np.random.default_rng(120)
errors=[]
for _ in range(128):
    z=rng.uniform(-6,6,2)
    d=rng.uniform(0,25/8)
    coeff,dx,dy=rng.normal(size=(3,19))
    values=(coeff[None,:],dx[None,:],dy[None,:])
    F=lifted(z[:1],z[1:],np.array([d]),values)[0]
    c0,cx,cy=(a.copy() for a in (coeff,dx,dy))
    phi=z[0]+d
    idx=[1,4]
    c0[idx]*=phi
    cx[idx]=cx[idx]*phi+coeff[idx]
    cy[idx]*=phi
    S=tensor(c0[:6])
    y=rng.normal(size=3)
    H=tensor([0,0,0,*rng.normal(size=3)])[1:,1:]
    a,b,c=H[0,0],H[0,1],H[1,1]
    Yprime=[np.r_[y[i+1],H[i]] for i in range(2)]
    rr=z@z
    h2=1-(1-rr/KAPPA)**3 if rr<KAPPA else 1
    dh2=6*(1-rr/KAPPA)**2*z/KAPPA if rr<KAPPA else z*0
    ds=np.array([y@tensor(n[:6])@y+2*y@S@der for n,der in zip((cx,cy),Yprime)])
    f=rng.normal(size=2)
    w=2*(z*f[0]+np.array([-z[1],z[0]])*f[1])/rr if rr<KAPPA else f
    zeta=np.r_[a,b,c,y,f[0]*y,f[1]*y]
    coeff_flux=y@tensor(dx[6:12]+dy[12:18])@y+2*sum(
        y@tensor(coeff[start:start+6])@der for start,der in zip((6,12),Yprime))
    cofactor=np.array([[c,-b],[-b,a]])
    div=coeff_flux+2*coeff[18]*(a*c-b*b)+np.array([dx[18],dy[18]])@cofactor@y[1:]
    evaluated=(a+c)**2-y[1:]@y[1:]+(1-1/rr)*h2*(y@S@y)+h2*(y@S@y)*(w@w)
    evaluated+=w@(h2*ds+dh2*(y@S@y))+div
    errors.append(abs(zeta@F@zeta-evaluated)/max(1,abs(evaluated)))
assert max(errors)<1e-12
print("Cartesian B2 lift at 128 random jets, max relative/scaled discrepancy",max(errors))
