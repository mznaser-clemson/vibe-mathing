import numpy as np, glob,hashlib,sys,time
from math import comb,factorial
from flint import fmpq as Q,fmpq_mpoly_ctx,fmpq_mat,fmpz_mat
import solver
from functools import lru_cache
ctx=fmpq_mpoly_ctx.get(('X','Y'))
X,Y=ctx.gens()
Z=X*0;one=Z+1
def rat(x):return Q(*float(x).as_integer_ratio())
def check(p):
    table=open('proof.md',encoding='utf8').read()
    assert hashlib.sha256(open(p,'rb').read()).hexdigest() in table
    z=dict(np.load(p))
    assert all(v.dtype==np.float64 and np.isfinite(v).all() for k,v in z.items() if k!='fmt')
    assert z['B0']==2 and z['KA2']==18.25 and np.array_equal(z['PH'],[1,-1])
    assert np.array_equal(z['far']*64,[77,35,82,-60,1])
    a,b=z['b1'],z['b2'];C=z['C'];rho=z['rho']
    assert a[0]==-z['dp'] and b[0]==0 and a[-1]==b[-1]==37/8
    assert np.all(np.diff(a)>0) and np.all(np.diff(b)>0)
    def clamp(u):return np.r_[[u[0]]*3,u,[u[-1]]*3]
    for k,u in [('k1',a),('k0',b),('k2',np.r_[-b[:0:-1],b])]:
        assert np.array_equal(clamp(u),z[k])
    assert C.shape==(19,len(a)+2,2*len(b)+1) and rho.shape==(len(b)+2,)
    for v in [C,rho]:
        assert np.array_equal(v*2**30,np.rint(v*2**30))
    parity=[1,1,-1,1,-1,1]*2+[-1,-1,1,-1,1,-1]+[1]
    assert np.array_equal(C,C[:,:,::-1]*np.array(parity)[:,None,None])
    edge=np.array([77,0,0,35,0,35,1,41,0,1,0,1,0,0,41,0,0,0,-60])/64
    assert (C[:,-1,:]==edge[:,None]).all() and (C[:,:,-1]==edge[:,None]).all() and rho[-1]==0
    return z
paths=sorted(glob.glob('certificate-069/slabs/*.npz'))
zs=[check(p) for p in paths]
assert len(zs)==12 and zs[0]['dm']==0 and zs[-1]['dp']==25/8 and all(u['dp']==v['dm'] for u,v in zip(zs,zs[1:])) and all(z['dp']>z['dm'] for z in zs)
ka=Q(73,4)
@lru_cache(None)
def basis(k,l,h,Tid):
    t=l+(h-l)*(X if Tid==0 else Y)
    i=next(i for i in range(len(k)-1) if k[i]<=l<h<=k[i+1])
    d={i:one}
    for j in range(1,4):
        tmp={}
        for u,p in d.items():
            q=p*(t-k[u])/(k[u+j]-k[u])
            tmp[u]=tmp.get(u,Z)+q
            tmp[u-1]=tmp.get(u-1,Z)+p-q
        d=tmp
    assert sum(d.values())==one
    return d
def spline(z,x0,x1,y0,y1):
    k1,k2,k0=(tuple(map(rat,z[n])) for n in ['k1','k2','k0'])
    b1=basis(k1,x0,x1,0);b2=basis(k2,y0,y1,1)
    b=[(i,j,a*b) for i,a in b1.items() for j,b in b2.items()]
    fields=[sum(rat(c[i,j])*p for i,j,p in b) for c in z['C']]
    rho=sum(p*rat(z['rho'][i]) for i,p in basis(k0,y0,y1,1).items())
    return fields,rho
def sym(v):
    a,b,c,d,e,f=v
    return [[a,b,c],[b,d,e],[c,e,f]]
def forms(F,coords,d,outer,far=False):
    x0,x1,y0,y1=coords
    dx=x1-x0;dy=y1-y0;x=x0+X*dx;y=y0+Y*dy
    R=x*x+y*y
    phi=Z if d is None else x+d
    S=sym([F[0],phi*F[1],F[2],F[3],phi*F[4],F[5]])
    As=[sym(F[6:12]),sym(F[12:18])]
    W=F[18]
    def diff(p,j):return p.derivative(j)/(dy if j else dx)
    if outer:
        low=max(ka,y0*y0+(0 if x0<=0<=x1 else min(x0*x0,x1*x1)))
        high=y1*y1+max(x0*x0,x1*x1)
        V=one/ka if far else (low+high-R)/(low*high)
        scale=1-V;beta=one;extra=Z;dirs=[[one,Z],[Z,one]]
    else:
        u=R/ka;q=(3-3*u+u*u)/ka
        scale=(R-1)*q;beta=4*q;extra=6*(1-u)**2/ka
        dirs=[[2*q*x,2*q*y],[-2*q*y,2*q*x]]
    M={}
    def add(i,j,p):
        key=(min(i,j),max(i,j))
        M[key]=M.get(key,Z)+(p if i==j else p/2)
    add(0,0,one);add(2,2,one);add(0,2,2+2*W);add(1,1,-2*W)
    add(4,4,-one);add(5,5,-one)
    add(4,2,diff(W,0));add(5,1,-diff(W,0));add(4,1,-diff(W,1));add(5,0,diff(W,1))
    deriv=[[4,0,1],[5,1,2]]
    for i in range(3):
        for j in range(3):
            s=S[i][j]
            ds=[diff(s,k) for k in range(2)]
            if d is None and 1 in (i,j) and i!=j:ds[0]+=F[1 if i+j==1 else 4]
            add(3+i,3+j,scale*s+sum(diff(As[k][i][j],k) for k in range(2)))
            for k in range(2):
                add(3+i,deriv[k][j],2*As[k][i][j])
            for l in range(2):
                v=6+3*l+i
                add(v,6+3*l+j,beta*s)
                add(v,3+j,(2*extra*s if l==0 else Z)+sum(dirs[l][k]*ds[k] for k in range(2)))
                for k in range(2):add(v,deriv[k][j],2*dirs[l][k]*s)
    return {k:p for k,p in M.items() if p}
@lru_cache(None)
def transform(n):
    return fmpz_mat([[comb(j,i)*factorial(i)*factorial(n-i) for i in range(n+1)] for j in range(n+1)])
def barn(p,n,m):
    a=fmpq_mat(n+1,m+1)
    for (i,j),v in p.terms():a[int(i),int(j)]=v
    b,d=a.numer_denom()
    c=transform(n)*b*transform(m).transpose()
    return c,int(d)*factorial(n)*factorial(m)
def controls(M):
    n,m=map(int,map(max,zip(*(v.degrees() for v in M.values()))))
    F=np.zeros((n+1,m+1,12,12))
    for (i,j),p in M.items():
        c,d=barn(p,n,m)
        F[:,:,i,j]=F[:,:,j,i]=np.array([((int(t)<<44)//d)/2**44 for t in c.entries()]).reshape(n+1,m+1)
    assert abs(F).max()<128
    return F
if __name__=='__main__' and 'test' in sys.argv:
    print('structure ok')
    z=zs[-1]
    coords=tuple(map(rat,[-3.125,-3.0625,0,.265625]))
    f,rho=spline(z,*coords)
    M=forms(f,coords,None,False)
    q=controls(M)
    print(q.shape,np.linalg.eigvalsh(q).min(),solver.box(q))
    start=time.time()
    for i in range(50):
        m=forms(f,coords,None,False);q=controls(m)
    print('sec per matrix box',(time.time()-start)/50)

def wall(f,rho,coords):
    # exact Bernstein positivity of the three principal tests 
    u,v,w,c,e,t=f[6:12]
    p=u+rho.derivative(1)/(coords[3]-coords[2])
    for a in (c,t,t*p-(w+rho)**2):
        b,_=barn(a,3 if a is c or a is t else 6,3 if a is c or a is t else 6)
        if min(b.entries())<=0:return False
    return True
def slab(i):
    z=zs[i];dm,dp=rat(z['dm']),rat(z['dp'])
    xs=sorted(set(list(map(rat,z['b1']))+[-dm]))
    ys=list(map(rat,z['b2']))
    stats=[0,0,0,0,0,0];area=Q(0);wa=Q(0)
    def test(coords,level):
        nonlocal area,wa
        x0,x1,y0,y1=coords
        f,rho=spline(z,*coords)
        assert -dp<=x0<x1 and (x1<=-dm or x0>=-dm)
        strip=x1<=-dm
        ok=not strip or wall(f,rho,coords)
        status='wall'
        low=y0**2+(0 if x0<=0<=x1 else min(x0**2,x1**2))
        high=y1**2+max(x0**2,x1**2)
        count=0
        if ok:
            for outer in [False,True]:
                if outer and high<ka or not outer and low>ka:continue
                for d in [None if strip else dm,dp]:
                    M=forms(f,coords,d,outer)
                    F=controls(M)
                    status=solver.box(F)
                    if status[0]<0:
                        if status[0]==-5:raise AssertionError('residual')
                        ok=False;break
                    count+=F.shape[0]*F.shape[1];stats[3]+=status[0]
                if not ok:break
        if ok:
            stats[0]+=1;stats[1]+=count;stats[2]+=strip;stats[5]=max(level,stats[5])
            area+=(x1-x0)*(y1-y0)
            if strip:wa+=(x1-x0)*(y1-y0)
            return
        stats[4]+=1
        if level>=18:raise ValueError((i,coords,status))
        if x1-x0>=y1-y0:
            m=(x0+x1)/2;test((x0,m,y0,y1),level+1);test((m,x1,y0,y1),level+1)
        else:
            m=(y0+y1)/2;test((x0,x1,y0,m),level+1);test((x0,x1,m,y1),level+1)
    for x,y in zip(xs,xs[1:]):
        for t,u in zip(ys,ys[1:]):test((x,y,t,u),0)
    assert area==(Q(37,8)+dp)*Q(37,8) and wa==(dp-dm)*Q(37,8)
    print(i,stats,flush=True)
    return stats
def far():
    f=[one*v/64 for v in [77,0,0,35,0,35,1,41,0,1,0,1,0,0,41,0,0,0,-60]]
    M=forms(f,(Q(5),Q(6),Q(0),Q(1)),Q(0),True,True)
    F=controls(M)
    assert F.shape[:2]==(1,1)
    X=np.zeros(9)
    status=solver.solve(F[0,0],X,100)
    assert status>=0 and solver.verify(F[0,0],X)
    print('far OK',status)
if __name__=='__main__' and 'test' not in sys.argv:
    start=time.time()
    far()
    if len(sys.argv)>1:
        for i in sys.argv[1:]:slab(int(i))
    else:
        import multiprocessing as mp
        with mp.Pool(4) as pool:
            results=pool.map(slab,range(11,-1,-1))
        print('TOTAL',np.sum(results,axis=0))
    print('elapsed',time.time()-start)


