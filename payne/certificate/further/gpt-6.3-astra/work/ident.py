import sympy as s
r,t,w,T,V=s.symbols('r t w T V')
v,p,q,a,b,c,al,be,h,mu,nu,Y=s.symbols('v p q a b c al be h mu nu Y')
X=[v,p,a,c,al,be,Y]
S,L,U,H,A,D,E,G,B,I,O,o1,o2,o3,n2,n3=s.symbols('S L U H A D E G B I O o1 o2 o3 n2 n3')
Sp,Lp,Up,Hp,Ap,Dp,Ep,Gp,Op=s.symbols('Sp Lp Up Hp Ap Dp Ep Gp Op')
def check(z): assert s.cancel(z)==0,s.cancel(z)
def deriv(z,rules):return sum(z.diff(j)*l for j,l in rules.items())
dr={r:1,t:w*t-1,w:w*w-w/r+1-1/r**2,S:Sp,L:Lp,U:Up,H:Hp,A:Ap,D:Dp,E:Ep,G:Gp,O:Op,v:p,p:a,q:b}
dt={v:q,p:b+q/r,q:c-p/r}
sig=S*v*v+2*L*v*p+U*p*p+H*q*q
wr,wt=s.symbols('wr wt')
grad=al*(Sp*v+(Lp+2*S)*p+2*L*a)+be*(Lp*v+(Up+2*L)*p+2*U*a)+h*(Hp*q+2*H*b)+mu*((2*S+L/r)*q+2*L*b)+nu*((2*L+(U-H)/r)*q+2*U*b)+Y*(L/r*v+(U-H)/r*p+2*H*c)
check(grad.subs(dict(zip([al,be,h,mu,nu,Y],[wr*v,wr*p,wr*q,wt*v,wt*p,wt*q])))-wr*deriv(sig,dr)-wt*deriv(sig,dt))
f=A*v*v+2*D*v*p+E*p*p+G*q*q
g=2*B*v*q+2*I*p*q
u1,u2=s.symbols('u1 u2')
cof=deriv(p*c-q*b,{v:p,p:a,q:b,c:u1,b:u2})+deriv(q*a-p*b,{p:b,q:c,a:u2,b:u1})
check(cof-2*(a*c-b*b))
div=deriv(f,dr)+f/r+deriv(g,dt)+O*cof+Op*(c*p-b*q)
F=(a+c)**2-p*p-q*q+(1-r**-2)*sig+S*(al*al+mu*mu)+2*L*(al*be+mu*nu)+U*(be*be+nu*nu)+H*(h*h+Y*Y)+grad+div+2*(o1*(al*p-be*v)+o2*(q*mu-v*Y)+o3*(q*nu-p*Y)+n2*(al*Y-h*mu)+n3*(be*Y-h*nu))
M=s.hessian(F,X)/2
N=s.Matrix([t,-1,w,-1/r,w*t,-w,0])
rules={E:2*t*D-t*t*A-(1+O)/r,D:t*A+w*(t*S-L),U:1+2*t*L-t*t*S}
subs=[(o1,(w*t-1)*S+(t*Sp-Lp)/2),(o3,(U+H-t*L)/(2*r)+t*o2+w*(n3-t*n2)),(I,w*(1+O)-1/r+t*B-Op/2)]
for i,j in rules.items():subs.extend([(dr[i],deriv(j,dr)),(i,j)])
for z in M*N:check(z.subs(subs))
print('cofactor divergence, polar gradient and seven null rows verified')

# Check both coded triangular arrays against the independently differentiated form.
import ast
tree=ast.parse(open('work/end.py',encoding='utf-8-sig').read())
fn=next(x for x in ast.walk(tree) if isinstance(x,ast.FunctionDef) and x.name=='matrices')
env=dict(s0=S,s1=L,s2=U,s3=H,ds0=Sp,ds1=Lp,ds2=Up,ds3=Hp,
         o1=o1,o2=o2,o3=o3,n2=n2,n3=n3,L=s.Integer,ir=1/r,rv=1/r**2)
exec(compile(ast.Module([fn],type_ignores=[]),'matrices','exec'),env)
big=s.hessian(F,X+[q,b,h,mu,nu])/2
allblocks=env['matrices']((A,Ap,D,Dp,E,Ep,G,Gp,B,I,O,Op))
def square(tri):
    return s.Matrix(len(tri),len(tri),lambda i,j:tri[min(i,j)][abs(i-j)])
for z in big-s.diag(*map(square,allblocks)):check(z)
print('both assembled blocks checked against Hessian')
# At k, derivatives of S0 and all unconstrained flux derivatives may be arbitrary
aa,eta=s.symbols('aa eta')
lim={L:0,Lp:0,U:1,H:1,Up:0,Hp:0,O:-1,Op:eta,D:S/2,E:0,G:aa,I:-aa/2,o1:-S/2,o2:-B,o3:aa/2-eta/2,n2:0,n3:0}
for ids in [[2,5],[3,6],[8,9,11]]:
    d=s.eye(12)[:,ids[0]]-sum((s.eye(12)[:,j] for j in ids[1:]),s.zeros(12,1))
    for z in (big*d).subs(lim):check(z)
print('three k null columns verified')

