import end as e
from flint import arb as A
import ast
# Evaluate the actual models at the listed points, copying the function in memory
src=open('work/end.py',encoding='utf-8-sig').read()
fn=next(x for x in ast.parse(src).body if isinstance(x,ast.FunctionDef) and x.name=='setup')
fn.body[-1]=ast.parse('return locals()').body[0]
fn.name='controls'
exec(compile(ast.Module([fn],type_ignores=[]),'controls','exec'),e.__dict__)
lines=open('proof.md',encoding='utf-8').read().splitlines()
def evaluate(x):
    cuts=sorted(set(e.ui+e.ug+e.uo))
    l,h=next((l,h) for l,h in zip(cuts,cuts[1:]) if e.K*l<A(x)<e.K*h)
    d=e.controls(l,h)
    def val(p):return p.poly()((A(x)-d['center'])/d['step'])
    return d,val
errors=[]
def compare(p,q):
    err=abs(p-A(q));assert err<A('5.01e-11'),(p,q,err)
    errors.append(float(err))
for row in lines[357:365]:
    x,par,*values=[c.strip() for c in row.split('|')[1:-1]]
    d,val=evaluate(x)
    F=d['even' if par=='e' else 'odd']
    ps=[d[n] for n in ['s0','s2','s3','o1','o3']]+[F[i] for i in [10,0,2,4,6,8,9]]
    for p,q in zip(ps,values,strict=True):
        if q:compare(val(p),q)
for x,items in [('0.5',dict(s1='.0218178963',o2='.0241903650',n2='-.0067318617',n3='-.0138424739')),('3.2',dict(W='.2481560480',Wp='.0364270355')),('3.7',dict(W='.3325661889')),('4.5',dict(W='.3787660955',Wp='-.3426844442'))]:
    d,val=evaluate(x)
    for n,q in items.items():compare(val(d[n]),q)
print('D7 checked',len(errors),'max abs error',max(errors))

