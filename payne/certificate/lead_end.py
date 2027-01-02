"""Lead: own sampling test of END_eps0.8.npz, written from END_FORMAT.md and ENDPIECE.md section 1 only (endcheck.py not opened). NUMERICAL, no enclosure.
(1) the form F against its definition by differentiation in Cartesian coordinates, random cubic v; (2) smallest eigenvalues of the scaled forms at many r; (3) walls C5, C6; (4) C2."""
import sys, numpy as np, mpmath as mp
sys.dont_write_bytecode = True
mp.mp.dps = 40
z = np.load('END_eps0.8.npz'); M = mp.mpf
k = mp.findroot(mp.j1, 3.8317); J = mp.j0(k); T0 = 2*(1-J)
ui, uo, ug = [[M(float(x)) for x in z[n]] for n in ('ui', 'uo', 'ug')]; ie = int(z['ie']); re_ = k*ui[ie]; R0 = k*uo[-1]
cv = lambda A: [[M(float(x)) for x in c] for c in A]
I = {str(n): cv(z['I'][i]) for i, n in enumerate(z['I_names'])}; O = {str(n): cv(z['O'][i]) for i, n in enumerate(z['O_names'])}
GI, GO = cv(z['GI']), cv(z['GO']); tau, Ki, c1e, c1o, ome, omo = [M(float(z[n])) for n in ('tau', 'Kinf', 'c1e', 'c1o', 'ome', 'omo')]
for t in list(I.values())+list(O.values())+[GI, GO]:
    for i in range(1, len(t)): t[i][0] = t[i-1][3]
HI, HO, HG = [[k*(b-a) for a, b in zip(u, u[1:])] for u in (ui, uo, ug)]
def L(T, H, v=None, s=None):
    c = T[0]; c[0] = c[0] if v is None else v
    if s is not None: c[1] = c[0]+H[0]*s/3
def R(T, H, v=None, s=None):
    c = T[-1]; c[3] = c[3] if v is None else v
    if s is not None: c[2] = c[3]-H[-1]*s/3
om0 = T0**2*I['i_a00'][0][0]-3
L(I['i_om'], HI, (1+om0)/k, (1+om0)/k**2); L(I['i_b0'], HI, (om0+2)/T0, 0); L(I['i_a00'], HI, None, 0); L(I['i_a22'], HI, None, 0); C = I['pi_b0'][0][0]-I['pi_a01'][0][0]
s = k**4*I['i_s0'][-1][3]+k**2/T0**2; g = I['i_om'][-1][3]; a = 2/k-3*g; be = I['i_b0'][-1][3]
for n, v, d in (('i_n3', -g/k**2, None), ('i_o2', -be/k**2, None), ('i_n2', 0, None), ('i_a22', a/k, None), ('pi_om', -1, -g), ('pi_b0', be, None), ('pi_a22', a/k, None), ('pi_b1', -a/(2*k), None), ('pi_a11', 0, None), ('pi_a01', s/2, None)): R(I[n], HI, M(v), d)
eta = 3*(O['o_om'][0][1]+1)/HO[0]; bp = O['o_b0'][0][0]
for n, v, d in (('o_s0', s, None), ('o_s2', 1, 0), ('o_om', -1, eta), ('po_om', -1, eta), ('o_n3', 0, -eta), ('o_n2', 0, None), ('o_a00', k*I['i_a00'][-1][3], None), ('po_a00', C/k+k*I['pi_a00'][-1][3], None), ('o_a01', s/2, None), ('po_a01', s/2, None), ('o_o1', -s/2, None), ('o_a11', 0, None), ('po_a11', 0, None), ('po_b0', bp, None), ('o_o2', -bp, None), ('o_a22', a, None), ('po_a22', a, None), ('o_b1', -a/2, None), ('po_b1', -a/2, None), ('o_o3', a/2-eta/2, None)): L(O[n], HO, M(v), d)
GO[0][0] = GI[-1][3]
for n, v in (('o_s0', tau), ('o_s2', Ki), ('o_om', ome), ('po_om', omo), ('o_a01', c1e/2), ('o_b0', c1e/2), ('po_a01', c1o/2), ('po_b0', c1o/2)): R(O[n], HO, v)
for n in ('o_a00', 'o_a11', 'o_a22', 'o_b1', 'po_a00', 'po_a11', 'po_a22', 'po_b1'): R(O[n], HO, M(0))
R(GO, HO, M(0), 0)
def ev(T, us, u):
    i = max(0, min(len(us)-2, next((j for j in range(len(us)-1) if u.real < us[j+1].real), len(us)-2))); c = T[i]; t = (u-us[i])/(us[i+1]-us[i])
    return c[0]*(1-t)**3+3*c[1]*t*(1-t)**2+3*c[2]*t*t*(1-t)+c[3]*t**3
NM = 's0 s1 s2 s3 a00 a01 a11 a22 b0 om'.split()
def basic(r, o):
    """fields that need no derivative; dict"""
    u = r/k
    if r >= R0:
        w = omo if o else ome; c = (c1o if o else c1e)/2; return dict(zip(NM, (tau, M(0), Ki, Ki, M(0), c, M(0), M(0), c, w)), b1=M(0))
    if r > k:
        p = 'po_' if o else 'o_'; e = lambda n: ev(O[n], uo, u); s2 = e('o_s2'); return dict(zip(NM, (e('o_s0'), M(0), s2, s2, *[e(p+n) for n in ('a00', 'a01', 'a11', 'a22', 'b0', 'om')])), b1=e(p+'b1'))
    e = lambda n: ev(I[n], ui, u); t = (mp.j0(r)-J)/mp.j1(r); w = 1/r-mp.j0(r)/mp.j1(r); E = max(re_-r, 0); s0 = r**4*e('i_s0')+r**2/T0**2; s1 = r**3*E**2*e('i_s1'); s2 = 1+2*t*s1-t*t*s0; s3 = s2+r*r*E*E*e('i_s3')
    if o: return dict(zip(NM, (s0, s1, s2, s3, C/r+r*e('pi_a00'), e('pi_a01'), r*e('pi_a11'), r*e('pi_a22'), e('pi_b0'), e('pi_om'))), b1=r*e('pi_b1'))
    om = -1+(k-r)*e('i_om'); a00 = r*e('i_a00'); a01 = t*a00+w*(t*s0-s1); return dict(zip(NM, (s0, s1, s2, s3, a00, a01, 2*t*a01-t*t*a00-(1+om)/r, r*e('i_a22'), e('i_b0'), om)))
H = M(10)**-12
def D(f, r): return (f(r+H)-f(r-H))/(2*H)
def fields(r, o):
    f = basic(r, o); lo, hi = basic(r-H, o), basic(r+H, o); d = {n: (hi[n]-lo[n])/(2*H) for n in NM}
    if 'b1' not in f: t = (mp.j0(r)-J)/mp.j1(r); w = 1/r-mp.j0(r)/mp.j1(r); f['b1'] = w*(1+f['om'])-1/r+t*f['b0']-d['om']/2
    u = r/k
    if r < k:
        t = (mp.j0(r)-J)/mp.j1(r); w = 1/r-mp.j0(r)/mp.j1(r); e = lambda n: ev(I[n], ui, u); o2 = r*r*e('i_o2'); n2 = r**3*e('i_n2'); n3 = r*r*(k-r)*e('i_n3')
        f.update(o1=(w*t-1)*f['s0']+(t*d['s0']-d['s1'])/2, o2=o2, n2=n2, n3=n3, o3=(f['s2']+f['s3']-t*f['s1'])/(2*r)+t*o2+w*(n3-t*n2))
    else: f.update({n: (ev(O['o_'+n], uo, u) if r < R0 else O['o_'+n][-1][3]) for n in ('o1', 'o2', 'o3', 'n2', 'n3')})
    return f, d
X = {n: i for i, n in enumerate('v p q a b c al be ka mu nu ta'.split())}
def form(r, o):
    f, d = fields(r, o); F = mp.zeros(12); V = 1/r**2; W = V-1
    def A(x, y, c):
        i, j = X[x], X[y]; F[i, j] += M(c)/2; F[j, i] += M(c)/2
    s0, s1, s2, s3 = [f[n] for n in ('s0', 's1', 's2', 's3')]; a00, a01, a11, a22, b0, b1, om = [f[n] for n in ('a00', 'a01', 'a11', 'a22', 'b0', 'b1', 'om')]
    for x, y, c in (('a', 'a', 1), ('c', 'c', 1), ('a', 'c', 2), ('p', 'p', -1), ('q', 'q', -1), ('v', 'v', -W*s0), ('v', 'p', -2*W*s1), ('p', 'p', -W*s2), ('q', 'q', -W*s3),
      ('al', 'al', s0), ('mu', 'mu', s0), ('al', 'be', 2*s1), ('mu', 'nu', 2*s1), ('be', 'be', s2), ('nu', 'nu', s2), ('ka', 'ka', s3), ('ta', 'ta', s3),
      ('al', 'v', d['s0']), ('al', 'p', d['s1']+2*s0), ('al', 'a', 2*s1), ('be', 'v', d['s1']), ('be', 'p', d['s2']+2*s1), ('be', 'a', 2*s2), ('ka', 'q', d['s3']), ('ka', 'b', 2*s3),
      ('mu', 'q', 2*s0+s1/r), ('mu', 'b', 2*s1), ('nu', 'q', 2*s1+(s2-s3)/r), ('nu', 'b', 2*s2), ('ta', 'v', s1/r), ('ta', 'p', (s2-s3)/r), ('ta', 'c', 2*s3),
      ('v', 'v', d['a00']+a00/r), ('v', 'p', 2*(a00+d['a01']+(a01-b0)/r)), ('v', 'a', 2*a01), ('v', 'c', 2*b0), ('p', 'p', 2*a01+d['a11']+(a11-2*b1)/r), ('p', 'a', 2*a11), ('p', 'c', 2*(b1+d['om']/2)),
      ('q', 'q', 2*b0+d['a22']+(a22+2*b1)/r), ('q', 'b', 2*(a22+b1-d['om']/2)), ('a', 'c', 2*om), ('b', 'b', -2*om)): A(x, y, c)
    N = F.copy()
    for x, y, c in (('al', 'p', 2*f['o1']), ('be', 'v', -2*f['o1']), ('q', 'mu', 2*f['o2']), ('v', 'ta', -2*f['o2']), ('q', 'nu', 2*f['o3']), ('p', 'ta', -2*f['o3']), ('al', 'ta', 2*f['n2']), ('ka', 'mu', -2*f['n2']), ('be', 'ta', 2*f['n3']), ('ka', 'nu', -2*f['n3'])): A(x, y, c)
    return F, N, f
def identity(r, o, rng):
    """definition at the point r(cos,sin): cubic v, derivatives of sigma and Phi by differences"""
    th = M(rng.uniform(0, 6)); P = (r*mp.cos(th), r*mp.sin(th)); co = {(i, j): M(rng.normal()) for i in range(4) for j in range(4-i)}
    def jet(x):
        X1, X2 = x[0]-P[0], x[1]-P[1]; q = lambda i, n, y: M(0) if i < n else mp.ff(i, n)*y**(i-n); return {(m, n): sum(c*q(i, m, X1)*q(j, n, X2) for (i, j), c in co.items()) for m in range(3) for n in range(3-m)}
    def pol(x):
        j = jet(x); R_ = mp.sqrt(x[0]**2+x[1]**2); e = (x[0]/R_, x[1]/R_); n = (-e[1], e[0]); p = j[1, 0]*e[0]+j[0, 1]*e[1]; q = j[1, 0]*n[0]+j[0, 1]*n[1]
        h = lambda y, w: j[2, 0]*y[0]*w[0]+j[1, 1]*(y[0]*w[1]+y[1]*w[0])+j[0, 2]*y[1]*w[1]; return R_, e, n, j[0, 0], p, q, h(e, e), h(e, n), h(n, n)
    def sg(x): R_, e, n, v, p, q, *_ = pol(x); f = basic(R_, o); return f['s0']*v*v+2*f['s1']*v*p+f['s2']*p*p+f['s3']*q*q
    def Ph(x):
        R_, e, n, v, p, q, a_, b_, c_ = pol(x); f = fields(R_, o)[0]; pr = f['a00']*v*v+2*f['a01']*v*p+f['a11']*p*p+f['a22']*q*q+f['om']*(c_*p-b_*q); pt = 2*f['b0']*v*q+2*f['b1']*p*q+f['om']*(a_*q-b_*p); return (pr*e[0]+pt*n[0], pr*e[1]+pt*n[1])
    h = M(10)**-7; g_ = [(sg((P[0]+h*(i == 0), P[1]+h*(i == 1)))-sg((P[0]-h*(i == 0), P[1]-h*(i == 1))))/(2*h) for i in (0, 1)]
    dv = sum((Ph((P[0]+h*(i == 0), P[1]+h*(i == 1)))[i]-Ph((P[0]-h*(i == 0), P[1]-h*(i == 1)))[i])/(2*h) for i in (0, 1))
    R_, e, n, v, p, q, a_, b_, c_ = pol(P); w = [M(rng.normal()), M(rng.normal())]; wc = [w[0]*e[i]+w[1]*n[i] for i in (0, 1)]; S = sg(P)
    val = (a_+c_)**2-p*p-q*q-(1/r**2-1)*S+S*(w[0]**2+w[1]**2)+wc[0]*g_[0]+wc[1]*g_[1]+dv
    Z = mp.matrix([v, p, q, a_, b_, c_]+[w[0]*y for y in (v, p, q)]+[w[1]*y for y in (v, p, q)]); F, N, _ = form(r, o); return float(abs((Z.T*F*Z)[0]-val)/(1+abs(val))), float(abs((Z.T*N*Z)[0]-val)/(1+abs(val)))
if __name__ == '__main__':
    rng = np.random.default_rng(1); w = 0
    for r in (.03, .5, 1.7, 2.9, 3.2, 3.7, 3.9, 4.5, 6.2, 7.5):
        for o in (0, 1): w = max(w, *identity(M(r)+M('.00123'), o, rng))
    print('identity, largest relative difference', w)
    for r in ('0.5', '2.9', '3.5', '4.5'):
        for o in (0, 1): f = fields(M(r), o)[0]; print(r, 'eo'[o], *[mp.nstr(f[n], 10) for n in ('s0', 's2', 's3', 'o1', 'o3', 'om', 'a00', 'a01', 'a11', 'a22', 'b0', 'b1')])
    K = float(k); rr = np.r_[np.geomspace(1e-5, .3, 60), np.linspace(.3, 7.3, 700), K-np.geomspace(1e-7, .3, 60), K+np.geomspace(1e-7, .3, 60)]; worst = {}; mp.mp.dps = 50; H = M(10)**-18
    E7, E5 = [0, 1, 3, 5, 6, 7, 11], [2, 4, 8, 9, 10]
    for r in rr:
        r = M(float(r)); x = r-k if abs(r-k) < 1 else mp.sign(r-k)
        T = mp.eye(12); y = min(r, 1)
        for i in range(6, 12): T[i, i] = 1/y
        for n, l in (('a', ('be',)), ('c', ('ta',)), ('b', ('ka', 'nu'))):
            T[X[n], X[n]] = 1/x if r > 1 else M(1)
            for m in l: T[X[m], X[n]] = -1/x if r > 1 else 0
        for o in (0, 1):
            F, _, f = form(r, o); assert f['s0'] > 0 and f['s0']*f['s2'] > f['s1']**2 and f['s3'] > 0
            if r >= re_: assert abs(f['s1']) < 1e-30 and abs(f['s2']-f['s3']) < 1e-25
            if r < k and not o: t = (mp.j0(r)-J)/mp.j1(r); ww = 1/r-mp.j0(r)/mp.j1(r); N = mp.matrix([t, -1, 0, ww, 0, -1/r, ww*t, -ww, 0, 0, 0, 0]); res = mp.norm(F*N)/mp.norm(N)/(1+mp.mnorm(F, 'f')); worst['kernel residual'] = max(worst.get('kernel residual', (0, 0)), (float(res), float(r)))
            G = T.T*F*T
            for idx, nm in ((E7, '7'), (E5, '5')):
                ix = [i for i in idx if not (r < k and not o and i == 1)]; e = mp.eigsy(mp.matrix(len(ix), len(ix)) + mp.matrix([[G[i, j] for j in ix] for i in ix]), eigvals_only=True); key = ('eo'[o])+nm+('<' if r < k else '>'); m = (float(min(e)), float(r)); worst[key] = min(worst.get(key, (9e9, 0)), m)
    for n, v in worst.items(): print(n, v)
    lo = [9e9]*3
    for r in np.r_[np.linspace(float(re_)+1e-9, 7.2, 900)]:
        r = M(float(r)); fo, fe = fields(r, 1)[0], fields(r, 0)[0]; Gf = lambda x: M(0) if x >= R0 else ev(GI, ug, x/k) if x < k else ev(GO, uo, x/k); G, dG = Gf(r), D(Gf, r); m = re_**2/r**2
        for th in np.linspace(0, 1, 21):
            c2 = m+(1-m)*M(float(th)); s2 = 1-c2; w5 = -(c2*fo['a11']+s2*(fo['a22']+2*fo['b1'])); q1 = -s2*(fe['a11']-2*fe['b1'])-c2*fe['a22']; q3 = -fe['a00']+G/r+s2*(dG-2*G/r); q2 = mp.sqrt(s2)*(fe['b0']-fe['a01']+G)
            lo = [min(lo[0], float(w5)), min(lo[1], float(min(q1, q3))), min(lo[2], float(q1*q3-q2**2))]
    print('walls: C5, C6 diagonal, C6 determinant, minima', lo)
