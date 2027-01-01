"""Second checker for the meshes, written separately from wp-check.py, which it does not import.
  python -B mesh-recheck.py FILE [NPOINTS]          python -B mesh-recheck.py FILE controls
Method: a cell is the simplicial 3-chain [centre,a,b,c] over its wall triangles.
 A  all faces of all lifted tetrahedra, taken mod the lattice as oriented abstract simplices, must sum to the zero 2-chain;
 B  every tetrahedron has the sign of its chain coefficient (+): the chain is a sum of indicators, locally finite and constant by A;
 C  the constant is found by counting the tetrahedra that contain exact rational points, NOT from the volume;
 D  cell volumes by the divergence theorem from a far base point (not the cone apex), exact Fractions;
 E  area enclosure with directed decimal square roots;
 F  census of walls and faces per cell."""
import sys,json,random,copy
from fractions import Fraction as F
from decimal import Decimal as Dc,localcontext,ROUND_FLOOR,ROUND_CEILING
from collections import defaultdict
class Reject(Exception): pass
def req(c,m):
    if not c: raise Reject(m)
def det(a,b,c): return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def sub(a,b): return (a[0]-b[0],a[1]-b[1],a[2]-b[2])
def simplex(vs):
    """oriented simplex mod lattice -> (canonical key, sign); vs are (id,i,j,k)"""
    v=list(vs);s=1
    for i in range(len(v)):
        for j in range(len(v)-1-i):
            if v[j]>v[j+1]: v[j],v[j+1]=v[j+1],v[j];s=-s
    req(all(v[i]!=v[i+1] for i in range(len(v)-1)),'degenerate abstract simplex')
    o=v[0];return tuple((x[0],x[1]-o[1],x[2]-o[2],x[3]-o[3]) for x in v),s
def verify(M,npts=200,seed=12231):
    U=int(M['unit']);req(U>0,'unit');cen=M['centres'];nc=len(cen);nv=len(M['vertices'])
    for v in M['vertices']: req(len(v)==3 and all(isinstance(x,str) and x.lstrip('-').isdigit() for x in v),'vertex format')
    # lattice-periodic points scaled by 2: everything integral, one length unit = W=2U, period 2W
    W=2*U;Pd=2*W;X=[tuple(2*int(x) for x in v) for v in M['vertices']]+[tuple(U*x for x in c) for c in cen]
    pos=lambda r:(X[r[0]][0]+Pd*r[1],X[r[0]][1]+Pd*r[2],X[r[0]][2]+Pd*r[3])
    chain=defaultdict(int);vol=[0]*nc;far=(7*W,-5*W,3*W);tets=[];lo=hi=Dc(0);walls=defaultdict(int);mind=None
    for t,o,q in M['triangles']:
        req(len(t)==3,'not a triangle')
        R=[]
        for k,s in t:
            req(type(k) is int and 0<=k<nv and len(s)==3 and all(type(a) is int for a in s),'bad vertex reference');R.append((k,*s))
        for c,s in (o,q): req(type(c) is int and 0<=c<nc and len(s)==3 and all(type(a) is int for a in s),'bad cell reference')
        req((o[0],tuple(o[1]))!=(q[0],tuple(q[1])),'wall inside one lifted cell')
        A=[pos(r) for r in R]
        for (c,s),sg in ((o,1),(q,-1)):
            apex=(nv+c,*s);T=(apex,R[0],R[1],R[2]) if sg>0 else (apex,R[1],R[0],R[2])
            p=pos(apex);B=[pos(r) for r in T[1:]];d=det(sub(B[0],p),sub(B[1],p),sub(B[2],p))
            req(d>0,'B: tetrahedron not positive');mind=d if mind is None else min(mind,d)
            for i in range(4):
                k,sn=simplex(T[:i]+T[i+1:]);sn*=(-1)**i;z=chain[k]+sn
                if z: chain[k]=z
                else: del chain[k]
            # volume in the cell's own frame, base point far outside
            sh=[Pd*a for a in s];B=[(b[0]-sh[0]-far[0],b[1]-sh[1]-far[1],b[2]-sh[2]-far[2]) for b in B]
            vol[c]+=det(*B);tets.append((c,T,s))
        u,v=sub(A[1],A[0]),sub(A[2],A[0]);n2=(u[1]*v[2]-u[2]*v[1])**2+(u[2]*v[0]-u[0]*v[2])**2+(u[0]*v[1]-u[1]*v[0])**2
        req(n2>0,'flat triangle')
        with localcontext() as x:
            x.prec=60;r=Dc(n2).sqrt();x.prec=40
            x.rounding=ROUND_CEILING;h=r.next_plus();x.rounding=ROUND_FLOOR;l=r.next_minus()
        H=int(h)+1;L=int(l)-1;req(L>=0 and L*L<=n2<=H*H,'square root enclosure')   # exact re-check in integers
        lo+=0;walls['lo']+=L;walls['hi']+=H
        w,_=min((( (o[0],q[0],*(b-a for a,b in zip(o[1],q[1]))),0),((q[0],o[0],*(a-b for a,b in zip(o[1],q[1]))),0)));walls[w]+=1
    req(not chain,'A: face chain not zero (%d faces left)'%len(chain))
    V=[F(v,6*W**3) for v in vol];req(all(v==1 for v in V),'D: volumes '+str([float(v) for v in V]))
    Slo=F(walls.pop('lo'),8*W*W);Shi=F(walls.pop('hi'),8*W*W)   # 2*sum(area)/8, area=|cross|/2
    faces=[0]*nc
    for w in walls: faces[w[0]]+=1;faces[w[1]]+=1
    deg=points(tets,pos,X,nv,Pd,W,npts,seed) if npts else None
    return dict(S=(Slo,Shi),tets=len(tets),mind=F(mind,W**3),walls=len(walls),faces=faces,degrees=deg,nv=nv)
def points(tets,pos,X,nv,Pd,W,n,seed):
    import numpy as np
    B=np.empty((len(tets),2,3));cell=np.empty(len(tets),int)
    for i,(c,T,s) in enumerate(tets):
        Q=[pos(r) for r in T];B[i,0]=[min(q[a] for q in Q)/W-2*s[a] for a in range(3)];B[i,1]=[max(q[a] for q in Q)/W-2*s[a] for a in range(3)];cell[i]=c
    by=[np.nonzero(cell==c)[0] for c in range(cell.max()+1)];box=[(B[k,0].min(0)-1e-6,B[k,1].max(0)+1e-6) for k in by]
    rng=random.Random(seed);hist=defaultdict(int)
    for _ in range(n):
        p=[rng.randrange(Pd) for _ in range(3)];cnt=0
        for c,k in enumerate(by):
            for a in range(-2,3):
                for b in range(-2,3):
                    for d in range(-2,3):
                        q=(p[0]+Pd*a,p[1]+Pd*b,p[2]+Pd*d);f=np.array([z/W for z in q])
                        if (f<box[c][0]).any() or (f>box[c][1]).any(): continue
                        for i in k[((B[k,0]-1e-6<=f)&(f<=B[k,1]+1e-6)).all(1)]:
                            _,T,s=tets[i];Q=[sub(pos(r),tuple(Pd*z for z in s)) for r in T];e=[sub(z,q) for z in Q]
                            g=(det(e[1],e[2],e[3]),-det(e[0],e[2],e[3]),det(e[0],e[1],e[3]),-det(e[0],e[1],e[2]))
                            req(0 not in g,'sample point on a face, change seed')
                            cnt+=all(z>0 for z in g)
        hist[cnt]+=1
    req(set(hist)=={1},'C: covering degree '+str(dict(hist)));return dict(hist)
def dec(x,up):
    n=x.numerator*10**14;n=-((-n)//x.denominator) if up else n//x.denominator;return '%d.%014d'%divmod(n,10**14)
def report(R):
    print('ACCEPTED vertices',R['nv'],'tetrahedra',R['tets'],'min 6vol %.3e'%float(R['mind']),'walls',R['walls'],'faces per cell',R['faces'],'covering degree at sample points',R['degrees'])
    print('S in [%s, %s]'%(dec(R['S'][0],0),dec(R['S'][1],1)),flush=True)
def controls(M):
    bad=0
    def run(name,f,want=True,npts=0):
        nonlocal bad;A=copy.deepcopy(M);f(A)
        try: verify(A,npts);r='accepted'
        except Reject as e: r='rejected: '+str(e)[:110]
        ok=(r[0]=='r')==want;bad+=not ok;print('%-58s %s  %s'%(name,r,'ok' if ok else 'WRONG'),flush=True)
    T=M['triangles']
    def centre(A): A['centres'][3][0]+=1
    def relabel(A): A['triangles'][5][1]=[A['triangles'][5][1][0],[x+(i==2) for i,x in enumerate(A['triangles'][5][1][1])]]
    def double(A): A['triangles']=A['triangles']*2
    def flip(A):
        L=A['triangles'];own={}
        for j,(t,o,q) in enumerate(L):
            for i in range(3):
                a,b,c=t[i],t[(i+1)%3],t[(i+2)%3];k=str((b,a,o,q))
                if k in own:
                    j2,d=own[k];L[j]=[[a,d,c],o,q];L[j2]=[[d,b,c],o,q];return
                own[str((a,b,o,q))]=(j,c)
        raise RuntimeError('no edge')
    def nudge(A):   # whole-orbit-free shift of one vertex by 1e-9: still a partition, volumes wrong
        v=A['vertices'][T[9][0][1][0]];v[1]=str(int(v[1])+int(A['unit'])//10**9)
    def split(A):   # duplicate a vertex id for one triangle only: crack of width zero
        A['vertices'].append(list(A['vertices'][T[7][0][0][0]]));A['triangles'][7][0][0][0]=len(A['vertices'])-1
    def point(A): t=A['triangles'][11][0];t[1]=t[0]
    def nofix(A): A['triangles']=[x for x in A['triangles'] if not (x[1][0]==0 or x[2][0]==0)]
    def same(A): A['triangles'][3][2]=A['triangles'][3][1]
    run('unchanged',lambda A:None,False)
    run('cell centre moved by 1/2',centre);run('one wall triangle: owner shifted by a period',relabel)
    run('all triangles listed twice (degree 2, chain still zero)',double);run('one diagonal flipped (still a partition, wrong volumes)',flip)
    run('one vertex moved by 1e-9',nudge);run('crack of width zero (duplicated vertex id)',split);run('degenerate triangle',point)
    run('all walls of cell 0 removed (hole)',nofix);run('wall with both sides in the same lifted cell',same)
    print('ALL CONTROLS OK' if not bad else 'CONTROL FAILURE');return bad
if __name__=='__main__':
    M=json.load(open(sys.argv[1]))
    if sys.argv[2:]==['controls']: sys.exit(controls(M))
    try: report(verify(M,int(sys.argv[2]) if len(sys.argv)>2 else 200))
    except Reject as e: print('REJECTED',e);sys.exit(1)
