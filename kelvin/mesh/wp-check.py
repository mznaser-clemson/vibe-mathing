"""Exact checker. Reads only the given mesh file. python -B wp-check.py FILE [TARGET]
Data: integers. unit U = one length unit. The period lattice is 2Z^3. centres c are in half units. A reference [k,[a,b,c]] means item k moved by 2(a,b,c).
Each triangle [t,o,q] is a wall piece between cells o and q. Cell o is the union of the cones from its centre over its triangles.
Checks, all in integer arithmetic (asserts are explicit raises, so python -O changes nothing):
 1 every cone tetrahedron has positive determinant, in o with the listed orientation, in q with the reversed one;
 2 in each cell each directed edge (relative to the cell) occurs once and its reverse once, so cone side faces cancel in opposite pairs;
 3 every cell has volume exactly 1.
Then the sum of all tetrahedron indicators over the lattice is constant (all face normals cancel) and equals total volume 8 / period volume 8 = 1: a partition.
Area: each square root is replaced by an integer upper bound. S = 2 * (area of all triangles) / 8."""
import json, sys
from math import isqrt
from fractions import Fraction as F
SC = 10**24
class Bad(Exception): pass
def need(ok,msg):
    if not ok: raise Bad(msg)
def is3(v): return len(v) == 3 and all(type(x) is int for x in v)
def check(M,target=None):
    U = int(M['unit']); need(U > 0 and U%2 == 0,'unit'); P = 2*U
    C = [[x*(U//2) for x in c] for c in M['centres']]; need(len(C) == 8 and all(is3(c) for c in M['centres']),'centres')
    V = [tuple(int(x) for x in p) for p in M['vertices']]; need(all(len(p) == 3 for p in V),'vertices')
    vol = [0]*8; count = [0]*8; edges = [set() for _ in range(8)]; area = 0; mind = None; U4 = U**4
    for t,o,q in M['triangles']:
        need(len(t) == 3 and all(type(k) is int and 0 <= k < len(V) and is3(s) for k,s in t),'triangle reference')
        need(all(type(c[0]) is int and 0 <= c[0] < 8 and is3(c[1]) for c in (o,q)) and o != q,'cell reference')
        for (ci,cs),tt in ((o,t),(q,t[::-1])):
            c = C[ci]; w = [(k,s[0]-cs[0],s[1]-cs[1],s[2]-cs[2]) for k,s in tt]
            (ax,ay,az),(bx,by,bz),(dx,dy,dz) = ([V[k][0]+P*i-c[0],V[k][1]+P*j-c[1],V[k][2]+P*l-c[2]] for k,i,j,l in w)
            D = ax*(by*dz-bz*dy)+ay*(bz*dx-bx*dz)+az*(bx*dy-by*dx); need(D > 0,'tetrahedron not positive')
            vol[ci] += D; count[ci] += 1; mind = D if mind is None or D < mind else mind; E = edges[ci]
            for e in ((w[0],w[1]),(w[1],w[2]),(w[2],w[0])): need(e not in E,'edge used twice'); E.add(e)
        ux,uy,uz,vx,vy,vz = bx-ax,by-ay,bz-az,dx-ax,dy-ay,dz-az
        nx,ny,nz = uy*vz-uz*vy,uz*vx-ux*vz,ux*vy-uy*vx; s = nx*nx+ny*ny+nz*nz
        area += isqrt(s*SC*SC//U4)+1            # > SC * (twice the triangle area)
    for E in edges: need(all((b,a) in E for a,b in E),'open edge')
    need(vol == [6*U**3]*8,'volume not 1')
    S = F(area,8*SC)                            # 2 * (area/2) / 8
    if target is not None: need(S < target,'target not met')
    return S,count,F(mind,U**3),len(V)
if __name__ == '__main__':
    M = json.load(open(sys.argv[1]))
    try: S,count,mind,nv = check(M,F(sys.argv[2]) if len(sys.argv) > 2 else None)
    except Bad as e: print('REJECTED:',e); sys.exit(1)
    up = -((-S.numerator*10**12)//S.denominator)
    print(nv,'vertices',len(M['triangles']),'triangles; per cell',count,'; smallest 6*volume of a tetrahedron %.3e'%float(mind))
    print('CERTIFIED: partition of space, period 2Z^3, eight cells of volume exactly 1, S <= %d.%012d'%divmod(up,10**12))
    if len(sys.argv) > 2: print('below target',sys.argv[2])
