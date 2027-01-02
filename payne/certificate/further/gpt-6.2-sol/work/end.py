"""Independent reading and sampling of proof.md D1-D6."""
import hashlib
from pathlib import Path

import mpmath as mp
import numpy as np


class Data:
    def __init__(self, convert, k, J, max_delta=None):
        src = Path("certificate-069/END_eps0.8.npz")
        disk = np.load(src)
        self.k, self.J = k, J
        self.T = 2*(1-J)
        self.splines = {}
        self.changes = []
        for name in ("tau", "Kinf", "c1e", "c1o", "ome", "omo"):
            setattr(self, name, convert(float(disk[name])))
        names = ("I_names", "O_names", None, None)
        for keys, grid, tags in zip(("I", "O", "GI", "GO"), ("ui", "uo", "ug", "uo"), names):
            knots = [convert(float(x))*k for x in disk[grid]]
            rows = disk[keys] if tags else [disk[keys]]
            for name, row in zip(disk[tags] if tags else [keys], rows):
                coeff = [[convert(float(x)) for x in c] for c in row]
                self.splines[name] = (knots, coeff)
                for i in range(1, len(coeff)):
                    self.set(name, i, 0, coeff[i-1][3])
        self.re = self.splines["i_s0"][0][int(disk["ie"])]
        self.R = self.splines["o_s0"][0][-1]
        assert disk["ug"][0] == disk["ui"][int(disk["ie"])]
        v = self.at
        T = self.T
        om0 = T*T*v("i_a00", False)-3
        self.ends(False, {"i_om": (1+om0)/k, "i_b0": (om0+2)/T})
        self.ends(False, {"i_om": (1+om0)/k**2, "i_a00": 0, "i_b0": 0, "i_a22": 0}, True)
        self.C = v("pi_b0", False)-v("pi_a01", False)
        s = k**4*v("i_s0")+k*k/T**2
        g = v("i_om")
        a = 2/k-3*g
        beta = v("i_b0")
        self.ends(True, dict(i_n3=-g/k**2, i_o2=-beta/k**2, i_n2=0, i_a22=a/k,
                             pi_om=-1, pi_b0=beta, pi_a22=a/k, pi_b1=-a/(2*k),
                             pi_a11=0, pi_a01=s/2))
        self.ends(True, dict(pi_om=-g), True)
        self.ends(False, dict(o_s0=s, o_s2=1, o_om=-1, po_om=-1))
        eta = v("o_om", False, True)
        self.ends(False, dict(o_s2=0, po_om=eta), True)
        # Set the value before deriving the derivative control point.
        self.ends(False, dict(o_a00=k*v("i_a00"), po_a00=self.C/k+k*v("pi_a00"),
                              o_a01=s/2, po_a01=s/2, o_o1=-s/2, o_a11=0, po_a11=0,
                              po_b0=v("o_b0", False), o_o2=-v("o_b0", False),
                              o_a22=a, po_a22=a, o_b1=-a/2, po_b1=-a/2,
                              o_o3=a/2-eta/2, GO=v("GI"), o_n2=0, o_n3=0))
        self.ends(False, dict(o_n3=-eta), True)
        self.ends(True, dict(o_s0=self.tau, o_s2=self.Kinf, o_om=self.ome, po_om=self.omo,
                             o_a01=self.c1e/2, o_b0=self.c1e/2,
                             po_a01=self.c1o/2, po_b0=self.c1o/2, GO=0,
                             **{p+n: 0 for p in ("o_", "po_") for n in ("a00", "a11", "a22", "b1")}))
        self.ends(True, dict(GO=0), True)
        self.controls = s, g, a, eta, self.C
        if max_delta is not None:
            print("END sha256", hashlib.sha256(src.read_bytes()).hexdigest(),
                  "max correction", float(max(map(abs, self.changes))))
            print("constants", *(float(x) for x in (self.re, self.R, *self.controls)))
            assert max(map(abs, self.changes)) < max_delta

    def at(self, name, right=True, derivative=False):
        x, c = self.splines[name]
        if derivative:
            return 3*(c[-1][3]-c[-1][2])/(x[-1]-x[-2]) if right else 3*(c[0][1]-c[0][0])/(x[1]-x[0])
        return c[-1][3] if right else c[0][0]

    def set(self, name, i, j, x):
        c = self.splines[name][1]
        self.changes.append(x-c[i][j])
        c[i][j] = x

    def ends(self, right, vals, derivative=False):
        for name, value in vals.items():
            knots, c = self.splines[name]
            i = -1 if right else 0
            h = knots[i]-knots[-2] if right else knots[1]-knots[0]
            j = (2 if right else 1) if derivative else (3 if right else 0)
            if derivative:
                value = self.at(name, right) + (-1 if right else 1)*h*value/3
            self.set(name, i, j, value)

    def spl(self, name, r, ix=None):
        x, c = self.splines[name]
        if isinstance(r, np.ndarray):
            ix = np.searchsorted(x, r, side="right").clip(1, len(x)-1)-1 if ix is None else ix
            x = np.array(x)
            a,b,c,d = np.array(c)[ix].T
        else:
            if ix is None:
                ix = min(next((i for i in range(len(x)-1) if r < x[i+1]), len(x)-2), len(x)-2)
            a,b,c,d = c[ix]
        H = x[ix+1]-x[ix]
        t = (r-x[ix])/H
        s = 1-t
        return (a*s**3+3*b*t*s*s+3*c*t*t*s+d*t**3,
                3*((b-a)*s*s+2*(c-b)*s*t+(d-c)*t*t)/H)

    def bessel(self, r):
        if not isinstance(r, np.ndarray):
            if hasattr(r,"bessel_j"):
                return r.bessel_j(0),r.bessel_j(1)
            return mp.besselj(0,r), mp.besselj(1,r)
        # Series around zero, and Taylor expansion about k near its exact zero.
        j0 = np.ones_like(r)
        j1 = r/2
        a, b = j0.copy(), j1.copy()
        for i in range(1, 31):
            a = -a*r*r/(4*i*i)
            b = -b*r*r/(4*i*(i+1))
            j0 += a
            j1 += b
        near = r > self.k-0.5
        x = r[near]-self.k
        # (k+x) J0'' + J0' + (k+x) J0 = 0.
        coeff = [self.J, 0*r.dtype.type(1)]
        for i in range(30):
            prev = coeff[i-1] if i else 0
            coeff.append(-((i+1)**2*coeff[i+1]+self.k*coeff[i]+prev)/(self.k*(i+2)*(i+1)))
        j1[near] = -x*np.polynomial.polynomial.polyval(x, [i*coeff[i] for i in range(2,len(coeff))])
        j0[near] = self.J+x*x*np.polynomial.polynomial.polyval(x, coeff[2:])
        delta0 = j0-self.J
        delta0[near] = x*x*np.polynomial.polynomial.polyval(x, coeff[2:])
        return j0, j1, delta0

    def fields(self, r, part, ix=None, before_re=None):
        def spl(tag):
            return self.spl(tag, r, ix)
        z = r*0
        if part == "inner":
            bessel = self.bessel(r)
            j0,j1 = bessel[:2]
            delta0 = bessel[2] if len(bessel)==3 else j0-self.J
            t = delta0/j1
            w = 1/r-j0/j1
            td = w*t-1
            wd = w*w-w/r+1-1/r**2
            delta = self.k-r
            if before_re is None:
                e = np.maximum(self.re-r,0) if isinstance(r,np.ndarray) else max(self.re-r,0)
            else:
                e = self.re-r if before_re else z
            hs,hp = spl("i_s0")
            s0 = r**4*hs+r*r/self.T**2
            s0d = 4*r**3*hs+r**4*hp+2*r/self.T**2
            hs,hp = spl("i_s1")
            s1 = r**3*e*e*hs
            s1d = (3*r*r*e*e-2*r**3*e)*hs+r**3*e*e*hp
            s2 = 1+2*t*s1-t*t*s0
            s2d = 2*td*s1+2*t*s1d-2*t*td*s0-t*t*s0d
            hs,hp = spl("i_s3")
            s3 = s2+r*r*e*e*hs
            s3d = s2d+(2*r*e*e-2*r*r*e)*hs+r*r*e*e*hp
            o2 = r*r*spl("i_o2")[0]
            n2 = r**3*spl("i_n2")[0]
            n3 = r*r*delta*spl("i_n3")[0]
            o1 = td*s0+(t*s0d-s1d)/2
            o3 = (s2+s3-t*s1)/(2*r)+t*o2+w*(n3-t*n2)
            k0,kd = spl("i_om")
            om = -1+delta*k0
            omd = -k0+delta*kd
            a0,a0d = spl("i_a00")
            a00,a00d = r*a0,a0+r*a0d
            a2,a2d = spl("i_a22")
            a22,a22d = r*a2,a2+r*a2d
            b0,b0d = spl("i_b0")
            a01 = t*a00+w*(t*s0-s1)
            a01d = td*a00+t*a00d+wd*(t*s0-s1)+w*(td*s0+t*s0d-s1d)
            a11 = 2*t*a01-t*t*a00-delta*k0/r
            a11d = 2*td*a01+2*t*a01d-2*t*td*a00-t*t*a00d-omd/r+delta*k0/r**2
            b1 = w*delta*k0-1/r+t*b0-omd/2
            even = (a00,a01,a11,a22,b0,b1,om,a00d,a01d,a11d,a22d,omd)
            a0,a0d = spl("pi_a00")
            a00,a00d = self.C/r+r*a0,-self.C/r**2+a0+r*a0d
            a01,a01d = spl("pi_a01")
            a1,a1d = spl("pi_a11")
            a11,a11d = r*a1,a1+r*a1d
            a2,a2d = spl("pi_a22")
            a22,a22d = r*a2,a2+r*a2d
            b0 = spl("pi_b0")[0]
            b1 = r*spl("pi_b1")[0]
            om,omd = spl("pi_om")
            odd = (a00,a01,a11,a22,b0,b1,om,a00d,a01d,a11d,a22d,omd)
        elif part == "outer":
            s0,s0d = spl("o_s0")
            s2,s2d = spl("o_s2")
            s1,s1d,s3,s3d = z,z,s2,s2d
            o1,o2,o3,n2,n3 = (spl("o_"+x)[0] for x in ("o1","o2","o3","n2","n3"))
            def flux(prefix):
                values = [spl(prefix+x) for x in ("a00","a01","a11","a22","b0","b1","om")]
                return tuple(v for v,d in values)+tuple(values[i][1] for i in (0,1,2,3,6))
            even,odd = flux("o_"),flux("po_")
            t,w = None,None
        else:
            s0,s1,s2,s3 = self.tau+z,z,self.Kinf+z,self.Kinf+z
            s0d,s1d,s2d,s3d = z,z,z,z
            o1,o2,o3,n2,n3 = (self.at("o_"+x)+z for x in ("o1","o2","o3","n2","n3"))
            even = (z,self.c1e/2,z,z,self.c1e/2,z,self.ome,z,z,z,z,z)
            odd = (z,self.c1o/2,z,z,self.c1o/2,z,self.omo,z,z,z,z,z)
            t,w = None,None
        return ((s0,s1,s2,s3),(s0d,s1d,s2d,s3d),(o1,o2,o3,n2,n3),even,odd,t,w)


def matrix(r, fields, sector, scalar=False):
    s,ds,L,even,odd,_,_ = fields
    s0,s1,s2,s3 = s
    d0,d1,d2,d3 = ds
    o1,o2,o3,n2,n3 = L
    a00,a01,a11,a22,b0,b1,om,d00,d01,d11,d22,dom = even if sector=="even" else odd
    if scalar in ("rational","arb"):
        M = np.zeros((12,12),dtype=object)
    else:
        M = mp.matrix(12) if scalar else np.zeros((len(r),12,12),dtype=r.dtype)
    def add(i,j,c):
        if scalar in ("rational","arb"):
            c = type(r)(c)
        if i != j:
            c = c/2
        if scalar:
            M[i,j] += c
            if i != j:
                M[j,i] += c
        else:
            M[:,i,j] += c
            if i != j:
                M[:,j,i] += c
    v,p,q,a,b,c,al,be,ka,mu,nu,ta = range(12)
    for i,j,val in [(a,a,1),(c,c,1),(a,c,2),(p,p,-1),(q,q,-1),
                    (v,v,d00+a00/r),(v,p,2*(a00+d01+(a01-b0)/r)),
                    (v,a,2*a01),(v,c,2*b0),(p,p,2*a01+d11+(a11-2*b1)/r),
                    (p,a,2*a11),(p,c,2*b1+dom),(q,q,2*b0+d22+(a22+2*b1)/r),
                    (q,b,2*(a22+b1)-dom),(a,c,2*om),(b,b,-2*om)]:
        add(i,j,val)
    for start,factor in [(0,1-1/r**2),(6,1),(9,1)]:
        for i,j,val in [(0,0,s0),(0,1,2*s1),(1,1,s2),(2,2,s3)]:
            add(start+i,start+j,factor*val)
    for i,j,val in [(al,v,d0),(al,p,d1+2*s0+2*o1),(al,a,2*s1),(be,v,d1-2*o1),
                    (be,p,d2+2*s1),(be,a,2*s2),(ka,q,d3),(ka,b,2*s3),
                    (mu,q,2*s0+s1/r+2*o2),(mu,b,2*s1),(nu,q,2*s1+(s2-s3)/r+2*o3),
                    (nu,b,2*s2),(ta,v,s1/r-2*o2),(ta,p,(s2-s3)/r-2*o3),(ta,c,2*s3),
                    (al,ta,2*n2),(ka,mu,-2*n2),(be,ta,2*n3),(ka,nu,-2*n3)]:
        add(i,j,val)
    return M


EVEN = [0,1,3,5,6,7,11]
ODD = [2,4,8,9,10]


def wall(r,data,fields,part):
    _,_,_,even,odd = fields[:5]
    G,dG = data.spl("GI" if part=="inner" else "GO",r) if part!="far" else (r*0,r*0)
    a00,a01,a11,a22,b0,b1 = even[:6]
    A = -a22
    B = a22-a11+2*b1
    C = -a00+G/r
    D = dG-2*G/r
    E = b0-a01+G
    cap = 1-(data.re/r)**2
    def det(x):
        return (A+B*x)*(C+D*x)-E*E*x
    quad = B*D
    lin = B*C+A*D-E*E
    with np.errstate(divide="ignore", invalid="ignore"):
        vertex = np.where(quad>0, -lin/(2*quad), 0).clip(0,cap)
    a11,a22,_,b1 = odd[2:6]
    return [("C5 at c²=1",-a11,r*0),
            ("C5 at c²=min",-(1-cap)*a11-cap*(a22+2*b1),cap),
            ("C6 diagonal 1 at 0",A,r*0),("C6 diagonal 1 at cap",A+B*cap,cap),
            ("C6 diagonal 2 at 0",C,r*0),("C6 diagonal 2 at cap",C+D*cap,cap),
            ("C6 determinant at 0",det(0),r*0),("C6 determinant at cap",det(cap),cap),
            ("C6 determinant at vertex",det(vertex),vertex)]


def sample(d):
    rng = np.random.default_rng(74)
    minima = {}
    def record(name,r,values,squared_s=None):
        i = int(np.argmin(values))
        v = values[i]
        if name not in minima or v < minima[name][0]:
            minima[name] = (float(v),float(r[i]),None if squared_s is None else float(squared_s[i]))
    ld = np.longdouble
    rg = [(d.splines["i_s0"][0],"inner"),(d.splines["o_s0"][0],"outer"),
          ([d.R,d.R*10000],"far")]
    n_sample=0
    n_wall=0
    kernel=0
    for knots,part in rg:
        for j,(lo,hi) in enumerate(zip(knots,knots[1:])):
            u = np.r_[np.linspace(0,1,2002)[1:-1], rng.random(500),
                      10.**(-np.arange(2,13)), 1-10.**(-np.arange(2,13))].astype(ld)
            r = lo+(hi-lo)*u
            if lo==0:
                r = r[r>1e-5]
            f = d.fields(r,part,j)
            n_sample += len(r)
            s0,s1,s2,s3 = f[0]
            record("C2 s0",r,s0/r**2)
            record("C2 det",r,(s0*s2-s1*s1)/r**4)
            record("C2 s3",r,s3/r**2)
            for sector in ["even","odd"]:
                M = matrix(r,f,sector)
                for ix,label in [(EVEN,"7"),(ODD,"5")]:
                    B = M[:,ix][:,:,ix]
                    scale = np.sqrt(np.maximum(np.abs(np.diagonal(B,axis1=1,axis2=2)),1e-14))
                    B = np.asarray(B/scale[:,:,None]/scale[:,None,:],dtype=float)
                    if part=="inner" and sector=="even" and label=="7":
                        t,w = f[-2:]
                        z = np.c_[t,-1+0*r,w,-1/r,w*t,-w,0*r]*scale
                        z = np.asarray(z,dtype=float)
                        z /= np.linalg.norm(z,axis=1)[:,None]
                        kernel = max(kernel, np.abs(np.einsum("nij,nj->ni",B,z)).max())
                        # Remove the known kernel in scaled coordinates.
                        z[:,0] += np.where(z[:,0]>=0,1,-1)
                        z /= np.linalg.norm(z,axis=1)[:,None]
                        P = (np.eye(7)-2*z[:,:,None]*z[:,None,:])[:,:,1:]
                        B = P.transpose(0,2,1)@B@P
                    eig = np.linalg.eigvalsh(B)[:,0]
                    record("C4 "+part+" "+sector+" "+label,r,eig)
            sel = r>=d.re
            if np.any(sel):
                n_wall += int(sel.sum())
                ff = tuple(tuple(np.broadcast_to(v,r.shape)[sel] for v in entry) for entry in f[:5])
                for name,values,x in wall(r[sel],d,ff,part):
                    record(name,r[sel],values,x)
                assert np.all(s1[sel]==0) and np.all(s2[sel]==s3[sel])
    print("END sample",n_sample,"wall radii",n_wall,"max scaled kernel residual",kernel)
    for name, v in minima.items():
        print(name, *v)
    return minima


def high_precision(d, minima):
    points = [(mp.mpf(v[1]), "sample") for key,v in minima.items()
              if key.startswith("C4") and v[0]<1e-7]
    for j in (3,6,10,15,22):
        e = mp.mpf(10)**-j
        points.extend([(e,"zero"),(d.k-e,"k-"),(d.k+e,"k+"),
                       (d.re+e,"re+"),(d.R-e,"R-"),(d.R+e,"R+")])
    for r, label in points:
        part = "inner" if r<d.k else "outer" if r<d.R else "far"
        f = d.fields(r,part)
        out = []
        for sector in ("even","odd"):
            M = matrix(r,f,sector,scalar=True)
            for ids in (EVEN,ODD):
                B = mp.matrix([[M[i,j] for j in ids] for i in ids])
                D = mp.diag([1/mp.sqrt(abs(B[i,i])) for i in range(len(ids))])
                ev = mp.eigsy(D*B*D,eigvals_only=True)
                drop = int(part=="inner" and sector=="even" and ids==EVEN)
                if drop:
                    idx = sorted(range(len(ev)),key=lambda i:abs(ev[i]))[0]
                    ev = [ev[i] for i in range(len(ev)) if i!=idx]
                out.append(float(ev[0]))
        print("END mp",label,mp.nstr(r,30),*[f"{v:.4g}" for v in out])


def compare_controls(d):
    control=[
        ("0.5","inner",[.0390332731,.0452537222,.0313552471,-.0158855984,.0458505451,
                        -.0928631010,.1970533241,.7269032256,.1947539493,-.1368650050,.6814497566,.1516573931],
         [-.7455530098,-3.3044913217,.8974368500,.1435102560,.6280365091,-.2831888460,.0587705076]),
        ("2.9","inner",[.9859843015,.7855198464,.7880133021,-.4464830384,.0602395292,
                        -.7998517879,.0916210031,.4769608302,.3637007810,-.0476684253,.4656072561,.1512385250],
         [-.8233560729,.2289636066,.4662590817,-.0137432572,.2755857385,.4849288601,-.1715248429]),
        ("3.5","inner",[1.2884406345,.9650324119,.9650324119,-.5857578147,.0496733576,
                        -.9405205393,-.0778599135,.6351441675,.1943870019,-.1550674776,.5762371284,.0869096147],
         [-.9347930427,.2708617959,.5403373799,-.0231523026,.1250864466,.6222198572,-.0503101270]),
        ("4.5","outer",[1.7829442772,.9336611851,.9336611851,-.5945147900,-.1264931375,
                        -.9535768737,-.3570308730,.7670563513,-.1879312975,-.0241640594,.5625235799,.0279248462],
         [-.9594182193,.5512403603,.6046920070,-.0992831010,-.1243126703,.6079273946,.0383337187])]
    diffs=[]
    for r,region,expected,expected_odd in control:
        s,_,m,e,o,_,_=d.fields(mp.mpf(r),region)
        vals=[s[0],s[2],s[3],m[0],m[2],e[6],*e[:6]]
        diffs.extend(float(v)-x for v,x in zip(vals,expected))
        diffs.extend(float(v)-x for v,x in zip([o[6],*o[:6]],expected_odd))
    s,_,m,*_=d.fields(mp.mpf("0.5"),"inner")
    diffs.extend(float(v)-x for v,x in zip([s[1],m[1],m[3],m[4]],
                                         [.0218178963,.0241903650,-.0067318617,-.0138424739]))
    for radius,sign,values in [("3.2","GI",[.2481560480,.0364270355]),
                               ("3.7","GI",[.3325661889]),("4.5","GO",[.3787660955,-.3426844442])]:
        diffs.extend(float(v)-x for v,x in zip(d.spl(sign,mp.mpf(radius)),values))
    print("END D7 controls",len(diffs),"max absolute difference",max(map(abs,diffs)))
    assert max(map(abs,diffs))<5.01e-11


if __name__ == "__main__":
    mp.mp.dps=90
    k=mp.besseljzero(1,1)
    J=mp.besselj(0,k)
    ld=np.longdouble
    d=Data(ld,ld(str(k)),ld(str(J)),ld("1e-14"))
    hp=Data(mp.mpf,k,J)
    compare_controls(hp)
    result=sample(d)
    high_precision(hp,result)
