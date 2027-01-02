import slabs as s
import numpy as np
from scipy.interpolate import BSpline
rng=np.random.default_rng(173)
worst=0.;n=0
for z in s.zs:
    dm,dp=map(float,(z['dm'],z['dp']))
    def basis(k,x,j):return BSpline(k,np.eye(len(k)-4),3)(x,j)
    for x0,x1,y0,y1 in [(-dp,min(-dm,z['b1'][1]),0,z['b2'][1]),(z['b1'][-2],z['b1'][-1],z['b2'][-2],z['b2'][-1]),(z['b1'][-6],z['b1'][-5],z['b2'][2],z['b2'][3])]:
        coords=tuple(map(s.rat,(x0,x1,y0,y1)))
        f,rho=s.spline(z,*coords)
        for d in (None if x1<=-dm else s.rat(dm),s.rat(dp)):
            for outer in (True,False):
                M=s.forms(f,coords,d,outer)
                for test in range(3):
                    tx,ty=rng.random(2)
                    x=x0+(x1-x0)*tx;y=y0+(y1-y0)*ty
                    phi=0 if d is None else x+float(d)
                    u=x*x+y*y
                    def spl(i,j):
                        f=basis(z['k1'],x,i)@z['C']@basis(z['k2'],y,j)
                        a=f[:6].copy();a[[1,4]]*=phi
                        if i:a[[1,4]]+=raw[[1,4]]
                        return f,np.array(s.sym(a)),np.array([s.sym(f[6:12]),s.sym(f[12:18])])
                    raw,S,A=spl(0,0)
                    r1,S1,A1=spl(1,0);r2,S2,A2=spl(0,1)
                    Y=rng.normal(size=3);a,b,c=rng.normal(size=3)
                    v,p,q=Y
                    y1v=np.array([p,a,b]);y2v=np.array([q,b,c])
                    sig=Y@S@Y
                    grad=np.array([Y@S1@Y+2*Y@S@y1v,Y@S2@Y+2*Y@S@y2v])
                    div=Y@(A1[0]+A2[1])@Y+2*Y@A[0]@y1v+2*Y@A[1]@y2v+2*raw[-1]*(a*c-b*b)+r1[-1]*(p*c-q*b)+r2[-1]*(q*a-p*b)
                    w=rng.normal(size=2)
                    if outer:
                        low=max(18.25,y0**2+(0 if x0<=0<=x1 else min(x0*x0,x1*x1)))
                        high=y1**2+max(x0*x0,x1*x1)
                        V=(low+high-u)/(low*high);h=1;dh=np.zeros(2);W=w
                    else:
                        V=1/u;h=1-(1-u/18.25)**3;dh=6*(1-u/18.25)**2/18.25*np.array([x,y])
                        W=2/u*np.array([[x,-y],[y,x]])@w
                    direct=(a+c)**2-p*p-q*q-(V-1)*h*sig+h*sig*(W@W)+W@(dh*sig+h*grad)+div
                    vec=np.r_[a,b,c,Y,w[0]*Y,w[1]*Y]
                    mat=sum(float(g(s.rat(tx),s.rat(ty)))*vec[i]*vec[j]*(1 if i==j else 2) for (i,j),g in M.items())
                    worst=max(worst,abs(mat-direct)/(1+abs(direct)));n+=1
assert worst<1e-11
print('random polynomial vs spline/jet comparisons',n,'max scaled error',worst)

