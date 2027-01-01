"""Data of Figure 3: bounds along three one-parameter families of lattices. Selling parameters are exact rationals."""
import csv,json,time
from bound import *
t0=time.time();HERE=Path(__file__).resolve().parent
def selling_from_gram(g):
    """g: exact 3x3 Gram matrix of a basis. Selling reduction; returns p_ij=-a_i.a_j >= 0."""
    K=[[Q(0)]*4 for _ in range(4)]
    for i in range(3):
        for j in range(3): K[i+1][j+1]=Q(g[i][j])
    for i in range(1,4): K[0][i]=K[i][0]=-sum(K[i][1:])
    K[0][0]=-sum(K[0][1:])
    for _ in range(1000):
        bad=[(K[i][j],i,j) for i,j in E if K[i][j]>0]
        if not bad: return [-K[i][j] for i,j in E]
        _,i,j=max(bad);k,l=[m for m in range(4) if m not in (i,j)]
        M=[[0]*4 for _ in range(4)];M[i][i]=-1;M[j][j]=1;M[k][k]=1;M[k][i]=1;M[l][l]=1;M[l][i]=1
        K=[[sum(M[a][s]*K[s][t]*M[b][t] for s in range(4) for t in range(4)) for b in range(4)] for a in range(4)]
    raise ValueError('reduction did not stop')
def covol2(p):
    K=[[Q(0)]*4 for _ in range(4)]
    for x,(i,j) in zip(p,E): K[i][j]=K[j][i]=-x
    for i in range(4): K[i][i]=-sum(K[i])
    return det([r[1:] for r in K[1:]])
pts=[]
for k in range(201):                       # Bain path: basis (1,-1,-1),(-1,1,-1),(-1,-1,1) with third coordinate times c
    c2=Q(40+2*k,100);B=[(1,-1,-1),(-1,1,-1),(-1,-1,1)];g=[[x[0]*y[0]+x[1]*y[1]+c2*x[2]*y[2] for y in B] for x in B]
    pts.append(('bain',c2,selling_from_gram(g),{Q(1):'bcc',Q(2):'fcc'}.get(c2,'')))
for k in range(-81,121):                   # rhombohedral path: three unit vectors with equal angles alpha
    c=Q(k,180);pts.append(('rhombohedral',c,selling_from_gram([[1 if i==j else c for j in range(3)] for i in range(3)]),{Q(-1,3):'bcc',Q(0):'sc',Q(1,2):'fcc'}.get(c,'')))
m=[Q(x) for x in json.load(open(HERE/'min_lattice.json'))];tot=sum(m);b=[tot/6]*6;f=[tot/4,tot/4,Q(0),Q(0),tot/4,tot/4]
for k in range(201):                       # straight lines in p: bcc (t=0), lattice of the smallest balanced bound (t=1), fcc (t=2)
    t=Q(k,100);u,v,s=(b,m,t) if t<=1 else (m,f,t-1)
    pts.append(('through_minimum',t,[(1-s)*x+s*y for x,y in zip(u,v)],{0:'bcc',100:'min',200:'fcc'}.get(k,'')))
bad=wrong=balabove=0;worst=9;volerr=0;rows=[]
for name,t,p,mark in pts:
    assert min(p)>=0;cv=covol2(p);assert cv>0 and covol2([p[0]]*6 if p[0] else [Q(1)]*6)>0
    La,_=L_all(p);Lb,it=L_bal(p);vol,V,Mo=voronoi(p);s=float(cv)**(-1/3);volerr=max(volerr,abs(vol-1))
    aniso=max(abs(np.linalg.eigvalsh(Mo*6/V)-1));bad+=float(La)>V;worst=min(worst,V-float(La));balabove+=float(Lb)>V
    wrong+=float(L_bal(p,256)[0])>V
    rows.append([name,str(t),'%.10f'%float(t),mark]+['%.12f'%(float(x)*s) for x in p]+['%.9f'%float(La),'%.9f'%float(Lb),'%.12f'%V,'%.3e'%aniso,it]+[str(x) for x in p])
head=['path','parameter_exact','parameter','mark']+['p%d%d'%e for e in E]+['L','L_balanced','voronoi_perimeter','voronoi_moment_anisotropy','certificate_index_L_balanced']+['q%d%d'%e for e in E]
with open(HERE/'bound_paths.csv','w',newline='') as fh: w=csv.writer(fh);w.writerow(head);w.writerows(rows)
print('points',len(rows),'largest error of Voronoi volume %.1e'%volerr)
print('control: L > Voronoi perimeter at',bad,'points; smallest gap %.6f'%worst,'; L_balanced > Voronoi perimeter at',balabove,'points')
print('wrong scaling (det B^T B = 1 for 1/16) exceeds the Voronoi perimeter at',wrong,'of',len(rows))
for n in ('bain','rhombohedral','through_minimum'):
    r=[x for x in rows if x[0]==n]
    for c,nm in ((10,'L'),(11,'L_balanced'),(12,'Voronoi')):
        q=min(r,key=lambda x:float(x[c]));print(n,'lowest',nm,q[c],'at',q[1],q[3])
    for x in r:
        if x[3]: print('   ',x[3],x[1],x[10:13])
print('%.1f s'%(time.time()-t0))
