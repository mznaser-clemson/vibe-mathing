"""Integer checker for the 5.289 lattice bound. No numerical optimizer is used."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product,permutations,combinations
import base64,zlib
S=10**10
D=[(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
axes=[(1,0,0),(0,1,0),(0,0,1)]
V=D+[tuple(2*t for t in v) for v in axes]
edges=list(combinations(range(4),2))
chars=[range(4)]+edges
def odd(c,j):
    return j in c if j<4 else ((0 in c)!=(j-3 in c))
pairs=[(c,j) for c in chars for j in range(7) if odd(c,j)]
def require(ok,*why):
    if not ok:raise ValueError(why)
def outside(x):
    a,b,c=x
    return a*a,b*b,c*c,b*c,c*a,a*b
def det(g):
    a,b,c,d,e,f=g
    return a*b*c+2*d*e*f-a*d*d-b*e*e-c*f*f
def trace(h,g):
    a,b,c,d,e,f=h
    i,j,k,l,m,n=g
    return a*i+b*j+c*k+2*(d*l+e*m+f*n)
def lin(a,x,b,y):
    return tuple(a*s+b*t for s,t in zip(x,y))
def bernstein(x,y,z,w,n=0):
    if min(x,y,z,w)>=0:return
    require(x>=0 and w>=0 and n<22,'cubic')
    mid=x+3*y+3*z+w
    bernstein(8*x,4*(x+y),2*(x+2*y+z),mid,n+1)
    bernstein(mid,2*(y+2*z+w),4*(z+w),8*w,n+1)
@lru_cache(None)
def admissible(H,T,A,L):
    # L is the ceiling of the first multiplier times 10^6
    require(0<H<100 and 0<=T<100 and 0<=A<100 and L>0)
    t=Q(T,100);a=Q(A,100);g=1-Q(H,100);l=Q(L,10**6)
    d=l*l/(1-a*a);D=1/(1-t*t)
    c=l/(1+a);v=g/(1+t)
    require(d>=D and c>v)
    e=g*2*d*D/(d+D)
    # (2p+u-1-g)((1-u)d+ue) - u p^2, p=c+(v-c)u
    i=2*c-1-g;j=2*v-g
    bernstein(3*i*d,2*i*d+i*e+(j-i)*d-c*c,
              2*j*e+j*d-(j-i)*e-2*c*v,3*(j*e-v*v))
@lru_cache(None)
def forms(frame,H,T,kind,A,L):
    require(0<=frame<9 and kind in (0,1))
    admissible(H,abs(T),abs(A),L)
    g=1-Q(H,100)
    if frame<3:z,x,y=[axes[(frame+i)%3] for i in range(3)]
    else:
        i,j=edges[frame-3]
        z=lin(Q(1,2),D[i],Q(-1,2),D[j])
        x,y=[lin(Q(1,2),D[l],0,D[l]) for l in range(4) if l!=i and l!=j]
    def support(t):
        t=Q(t,100)
        if kind==0:return lin(2/(1-t),x,0,y),lin(0,x,2/(1+t),y)
        plus,minus=lin(1,x,1,y),lin(1,x,-1,y)
        return tuple(lin(1/(1-t),plus,s/(1+t),minus) for s in (1,-1))
    base=[lin(Q(L,10**6),v,0,v) for v in support(A)]
    mid=[lin(1,z,s*g,v) for s in (1,-1) for v in support(T)]
    return [tuple(Q(i)/(1+g) for i in v) for v in base+mid+[lin(1+g,z,0,x)]]
def scaled(row):
    *spec,w=row
    require(all(type(v)==int for v in row) and w>0)
    return [tuple(round(w*x) for x in v) for v in forms(*spec)]
def check_wall(item):
    if type(item)==int:
        require(0<=item<7)
        return tuple(S*x for x in outside(V[item])),S
    weights,planes,u=item
    require(len(weights)==28 and len(u)==6 and min(weights)>=0 and all(type(w)==int for w in weights+u))
    W=sum(weights)+sum(t[-1] for t in planes)
    require(W>0 and u[0]>0 and u[0]*u[1]>u[5]**2 and det(u)>0)
    extra=[(chars[max(0,t[0]-2)],scaled(t)) for t in planes]
    a,b,c,d,e,f=u
    for r in range(7):
        y=[0]*7
        for m,(ch,j) in zip(weights,pairs):
            if odd(ch,r):y[j]+=m
        l0,l1,l2,l3,l4,l5,l6=y
        tests=[v for ch,v in extra if odd(ch,r)]
        eps=(len(tests)+1)//2
        cache={}
        def evaluate(p):
            if p in cache:return cache[p]
            i,j,k=p
            t=abs(i)+abs(j)+abs(k)
            val=l0*abs(i+j+k)+l1*abs(i-j-k)+l2*abs(j-i-k)+l3*abs(k-i-j)+2*(l4*abs(i)+l5*abs(j)+l6*abs(k))+eps*t
            for vectors in tests:
                top=0
                for l,m,n in vectors:
                    cost=abs(l*i+m*j+n*k)
                    if cost>top:top=cost
                val+=top
            X=S*(a*i+f*j+e*k);Y=S*(f*i+b*j+d*k);Z=S*(e*i+d*j+c*k)
            require(val*val<=i*X+j*Y+k*Z,'wall',r,p)
            out=(i,j,k,t,val,X,Y,Z)
            cache[p]=out
            return out
        def split(p,q,s):
            A=p[4]*q[4]-p[5]*q[0]-p[6]*q[1]-p[7]*q[2]
            B=q[4]*s[4]-q[5]*s[0]-q[6]*s[1]-q[7]*s[2]
            C=s[4]*p[4]-s[5]*p[0]-s[6]*p[1]-s[7]*p[2]
            if A<=0 and B<=0 and C<=0:return
            A*=s[3]
            B*=p[3]
            C*=q[3]
            if B>A and B>=C:p,q,s=q,s,p
            elif C>A:p,q,s=s,p,q
            t=max(p[3],q[3])
            require(t<=2**35,'depth')
            h=t//p[3];j=t//q[3]
            m=evaluate((h*p[0]+j*q[0],h*p[1]+j*q[1],h*p[2]+j*q[2]))
            split(p,m,s)
            split(m,q,s)
        for sy,sz in product([1,-1],repeat=2):
            split(evaluate((1,0,0)),evaluate((0,sy,0)),evaluate((0,0,sz)))
    return tuple(u),W

def all_orders():
    actions=[tuple(edges.index(tuple(sorted((p[a],p[b])))) for a,b in edges)
             for p in permutations(range(4))]
    orbits=set()
    for x in permutations(range(6)):
        orbits.add(min(tuple(a[i] for i in x) for a in actions))
    require(len(orbits)==30)
    return sorted(orbits)
def root(order):
    terms=[outside([(u-v)//2 for u,v in zip(D[i],D[j])]) for i,j in edges]
    return [(0,tuple((60//j)*sum(terms[t][l] for t in order[:j])
                for l in range(6))) for j in range(1,7)]
def midpoint(x,y):
    i,g=x
    j,h=y
    k=max(i,j)
    return k+1,tuple((a<<(k-i))+(b<<(k-j)) for a,b in zip(g,h))
def main(target=5289):
    import certificate
    import struct
    data=[]
    for item in certificate.items:
        h,W=check_wall(item)
        data.append((h,12**3*16*1000**6*W**6))
    print(len(data),'wall certificates pass',flush=True)
    left=target**6*S**3
    @lru_cache(maxsize=100000)
    def check_vertex(idx,g):
        h,right=data[idx]
        delta=det(g)
        v=trace(h,g)
        require(v>=0 and delta>=0 and left*v**3<=right*delta,'vertex',idx,g)
    orders=all_orders()
    require(len(certificate.trees)==len(orders))
    leaves=deepest=0
    used=set()
    def visit(p,level):
        nonlocal leaves,deepest
        code=next(stream)
        if code>=0:
            require(code<len(data))
            leaves+=1
            deepest=max(deepest,level)
            used.add(code)
            for k,g in p:check_vertex(code,g)
            return
        i,j=divmod(-code,6)
        require(0<=i<j<6)
        x,y=p[i],p[j]
        mid=midpoint(x,y)
        p[i]=mid
        visit(p,level+1)
        p[i],p[j]=x,mid
        visit(p,level+1)
        p[j]=y
    for order,tree in zip(orders,certificate.trees):
        raw=zlib.decompress(base64.b64decode(tree))
        stream=(code for code, in struct.iter_unpack('<h',raw))
        visit(root(order),0)
        require(list(stream)==[])
    require(len(used)==len(data))
    print(len(orders),'roots,',leaves,'leaves,',6*leaves,'vertex checks, max depth',deepest)
    print('Verified P >=',target,'/',1000)
if __name__=='__main__': main()



