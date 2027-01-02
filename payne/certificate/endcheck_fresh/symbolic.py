"""Exact (sympy) part: derivation of F, of the wall terms, kernel, endpoint cancellations."""
import sympy as sp, itertools, sys, time
from formulas import *
H = sp.Rational(1, 2)
ok_all = True
def chk(name, exprs):
    global ok_all
    bad = [e for e in exprs if sp.simplify(sp.expand(sp.together(e))) != 0]
    print(('PROVED   ' if not bad else 'FAILED   ') + name + ('' if not bad else '  ' + str(bad)[:400]), flush=True)
    ok_all &= not bad

r, th = sp.symbols('r theta', positive=True)
# ---------- 1. F(Z_u) = D[u] + div Phi[u] for an arbitrary function u(r,theta) and arbitrary w=(w1,w2)
v = sp.Function('v')(r, th)
fn = {n: sp.Function(n)(r) for n in 's0 s1 s2 s3 o1 o2 o3 n2 n3 a00 a01 a11 a22 b0 b1 om'.split()}
w1, w2 = sp.symbols('w1 w2')
p = sp.diff(v, r); q = sp.diff(v, th) / r
a = sp.diff(v, r, 2); b = sp.diff(q, r); c = sp.diff(v, th, 2) / r**2 + p / r
sig = fn['s0']*v**2 + 2*fn['s1']*v*p + fn['s2']*p**2 + fn['s3']*q**2
grad = (sp.diff(sig, r), sp.diff(sig, th) / r)
Pr = fn['a00']*v**2 + 2*fn['a01']*v*p + fn['a11']*p**2 + fn['a22']*q**2 + fn['om']*(c*p - b*q)
Pt = 2*fn['b0']*v*q + 2*fn['b1']*p*q + fn['om']*(a*q - b*p)
divP = sp.diff(r*Pr, r)/r + sp.diff(Pt, th)/r
V = 1/r**2
# with w=-grad/(2 sig): sig|w|^2+w.grad = -|grad|^2/(4 sig) = -|grad sig^(1/2)|^2
g1, g2, S = sp.symbols('g1 g2 S', positive=True)
chk('completion of square: S|w|^2+w.g=-|g|^2/(4S) at w=-g/(2S)',
    [S*((g1/2/S)**2+(g2/2/S)**2) - (g1*g1+g2*g2)/2/S + (g1*g1+g2*g2)/4/S])
mine = (a+c)**2 - p**2 - q**2 - (V-1)*sig + sig*(w1**2+w2**2) + w1*grad[0] + w2*grad[1] + divP
cm = {n: fn[n] for n in 's0 s1 s2 s3 o1 o2 o3 n2 n3'.split()}
for n in 's0 s1 s2 s3'.split(): cm[n+'p'] = sp.diff(fn[n], r)
cm['ir'] = 1/r
fx = {n: fn[n] for n in 'a00 a01 a11 a22 b0 b1 om'.split()}
for n in 'a00 a01 a11 a22 om'.split(): fx[n+'p'] = sp.diff(fn[n], r)
M = form(cm, fx, H)
Z = dict(v=v, p=p, q=q, a=a, b=b, c=c, al=w1*v, be=w1*p, ka=w1*q, mu=w2*v, nu=w2*p, ta=w2*q)
Fz = sum((1 if x == y else 2)*m*Z[x]*Z[y] for (x, y), m in M.items())
chk('1. F(Z_u)=D[u]+div Phi[u] (arbitrary u, w, fields; no b0\',b1\' occurs, K=0 on Z_u)', [(mine - Fz).doit()])
chk('1b. no entry couples the 7- and the 5-block', [0 if ((x in V7) == (y in V7)) else 1 for x, y in M])
# Hessian components a,b,c in polar form, checked on all cubic monomials
X, Y = sp.symbols('X Y'); ex = []
for i in range(4):
    for j in range(4-i):
        m = X**i*Y**j; pol = {X: r*sp.cos(th), Y: r*sp.sin(th)}
        Hs = sp.hessian(m, (X, Y)).subs(pol); er = sp.Matrix([sp.cos(th), sp.sin(th)]); et = sp.Matrix([-sp.sin(th), sp.cos(th)])
        mp = m.subs(pol)
        ex += [(er.T*Hs*er)[0]-sp.diff(mp, r, 2), (er.T*Hs*et)[0]-sp.diff(sp.diff(mp, th)/r, r), (et.T*Hs*et)[0]-sp.diff(mp, th, 2)/r**2-sp.diff(mp, r)/r]
chk('1c. a,b,c are the Hessian components', ex)

# ---------- 2. wall, both orientations of theta-hat
t_, d = sp.symbols('t d', positive=True); G = sp.Function('G')
en, et_, ett, ent, u0 = sp.symbols('u_n u_t u_tt u_nt u')
A = {n: sp.Symbol(n) for n in 'a00 a01 a11 a22 b0 b1 om'.split()}
R = sp.sqrt(d*d+t_*t_); cc, ss = sp.symbols('c s')
unn = sp.Symbol('u_nn')
for sgn in (1, -1):   # n.rhat=c, n.that=sgn*s, T.rhat=s, T.that=-sgn*c
    rh = (cc, ss); thh = (sgn*ss, -sgn*cc)
    gr = (en, et_); Hm = ((unn, ent), (ent, ett))
    dot = lambda x, y: x[0]*y[0]+x[1]*y[1]
    bil = lambda x, y: sum(x[i]*Hm[i][j]*y[j] for i in range(2) for j in range(2))
    P, Q = dot(gr, rh), dot(gr, thh); aa, bb, ccc = bil(rh, rh), bil(rh, thh), bil(thh, thh)
    fr = A['a00']*u0**2+2*A['a01']*u0*P+A['a11']*P**2+A['a22']*Q**2+A['om']*(ccc*P-bb*Q)
    ft = 2*A['b0']*u0*Q+2*A['b1']*P*Q+A['om']*(aa*Q-bb*P)
    fl = sp.expand(cc*fr + sgn*ss*ft)
    red = lambda e: sp.simplify(sp.expand(e).subs(cc**4, (1-ss**2)**2).subs(cc**3, cc*(1-ss**2)).subs(cc**2, 1-ss**2))
    om_part = fl.coeff(A['om'])
    chk(f'2a. omega part of Phi.n = u_tt u_n - u_nt u_t (orientation {sgn})', [red(om_part-(ett*en-ent*et_))])
    ev = fl.subs({en: 0, ent: 0})
    chk(f'2b. even wall flux (orientation {sgn})', [red(ev - cc*(A['a00']*u0**2+2*ss*(A['a01']-A['b0'])*u0*et_+(ss**2*(A['a11']-2*A['b1'])+(1-ss**2)*A['a22'])*et_**2))])
    od = fl.subs({u0: 0, et_: 0, ett: 0})
    chk(f'2c. odd wall flux -> (C5) (orientation {sgn})', [red(od - cc*en**2*((1-ss**2)*A['a11']+ss**2*(A['a22']+2*A['b1'])))])
G0, G1 = sp.symbols('G0 G1')   # free 1-jet of G at r=R
chk("2d. rho_d' = c[G/r+s^2(G'-2G/r)] (G, G' free)", [sp.diff(d*t_/R**2, t_)*G0 + d*t_/R**2*sp.diff(R, t_)*G1 - d/R*(G0/R+t_**2/R**2*(G1-2*G0/R))])
# matrix (C6): -Phi.n+(rho e^2)'
e_, etg = sp.symbols('e e_t')
ev = -cc*(A['a00']*e_**2+2*ss*(A['a01']-A['b0'])*e_*etg+(ss**2*(A['a11']-2*A['b1'])+(1-ss**2)*A['a22'])*etg**2) \
     + cc*(G0/r+ss**2*(G1-2*G0/r))*e_**2 + 2*cc*ss*G0*e_*etg
m11 = -ss**2*(A['a11']-2*A['b1'])-(1-ss**2)*A['a22']; m12 = ss*(A['b0']-A['a01']+G0); m22 = -A['a00']+G0/r+ss**2*(G1-2*G0/r)
chk('2e. matrix (C6)', [ev-cc*(m11*etg**2+2*m12*etg*e_+m22*e_**2)])

# ---------- 3. kernel: F^e N = 0 on 0<r<k for arbitrary stored functions
names = ['i_s0', 'i_s1', 'i_s3', 'i_om', 'i_a00', 'i_a22', 'i_b0', 'i_o2', 'i_n2', 'i_n3']
T, W, iT2, k, re = sp.symbols('T W iT2 k r_e')
st = {n: (sp.Symbol(n), sp.Symbol(n+'p')) for n in names}
for e in (re - r, sp.Integer(0)):
    cmn = inner_mult(inner_common(st, r, T, W, iT2, e, H), st, r, T, W, k - r, H)
    Me = form(cmn, inner_e(cmn, st, r, T, W, k - r, H), H)
    N = dict(v=T, p=-1, a=W, c=-1/r, al=W*T, be=-W, ta=0)
    chk(f'3. F^e N=0, all stored functions free, e={e}', [sum(entry(Me, x, y)*N[y] for y in V7) for x in V7])
f0, f1, J = sp.Function('f0')(r), sp.Function('f1')(r), sp.Symbol('J')
odes = {sp.Derivative(f0, r): -f1, sp.Derivative(f1, r): f0 - f1/r}
tt = (f0-J)/f1; ww = 1/r - f0/f1
chk("3b. t'=wt-1, w'=w^2-w/r+1-1/r^2", [sp.diff(tt, r).subs(odes)-(ww*tt-1), sp.diff(ww, r).subs(odes)-(ww**2-ww/r+1-1/r**2)])

# ---------- 4. endpoint cancellations.
x = sp.Symbol('x')
def ser(num, den, n):    # Laurent polynomial of num/den up to x^n
    return sum(co for co in [sp.series(num/den, x, 0, n).removeO()])
def lowzero(name, mat, upto=0):
    bad = []
    for i, row in enumerate(mat):
        for j, en_ in enumerate(row):
            if j < i or (isinstance(en_, int)): continue
            E = sp.expand(en_)
            for m in range(-12, upto):
                cf = E.coeff(x, m)
                if cf != 0 and sp.simplify(sp.expand(cf)) != 0: bad.append((i, j, m, sp.factor(cf)))
    print(('PROVED   ' if not bad else 'FAILED   ') + name, str(bad)[:600] if bad else '', flush=True)
    global ok_all; ok_all &= not bad

def bess(c0, n, r0):   # Taylor coefficients of J0,J1 about r0 (r0=0 or symbol with J1(r0)=0,J0(r0)=J)
    if r0 == 0:
        a0 = sum((-1)**m*(x/2)**(2*m)/sp.factorial(m)**2 for m in range(n))
        a1 = sum((-1)**m*(x/2)**(2*m+1)/sp.factorial(m)/sp.factorial(m+1) for m in range(n))
        return a0, a1
    f, g = [J], [sp.Integer(0)]
    for j in range(n):
        f.append(-g[j]/(j+1))
        g.append(sp.simplify((r0*f[j] + (f[j-1] if j else 0) - (j+1)*g[j])/(r0*(j+1))))
    return sum(f[i]*x**i for i in range(n)), sum(g[i]*x**i for i in range(n))
def cubic(n, vals):   # general cubic with prescribed low coefficients
    cs = [vals[i] if i < len(vals) and vals[i] is not None else sp.Symbol(f'{n}_{i}') for i in range(4)]
    f = sum(cs[i]*x**i for i in range(4)); return f, sp.diff(f, x)
def trunc(E, n):
    E = sp.expand(E); return sum(E.coeff(x, m)*x**m for m in range(-12, n))
# r=0
a0, a1 = bess(J, 7, 0); NT = 9
g1s = sp.expand(a1/x)
inv = 1/g1s
iv = sp.series(inv, x, 0, NT+2).removeO()
t0 = trunc((a0-J)*iv/x, NT); w0 = trunc(1/x - a0*iv/x, NT)
T0 = sp.Symbol('T0', positive=True)   # J = 1-T0/2
t0 = sp.expand(t0.subs(J, 1-T0/2)); w0 = sp.expand(w0)
om0 = sp.Symbol('om0')
stz = {n: cubic(n, []) for n in names}
stz['i_a00'] = cubic('i_a00', [(om0+3)/T0**2, 0]); stz['i_om'] = cubic('i_om', [(1+om0)/k, (1+om0)/k**2])
stz['i_b0'] = cubic('i_b0', [(om0+2)/T0, 0]); stz['i_a22'] = cubic('i_a22', [None, 0])
pin = ['pi_a00', 'pi_a01', 'pi_a11', 'pi_a22', 'pi_b0', 'pi_b1', 'pi_om']
for n in pin: stz[n] = cubic(n, [])
cmn = inner_mult(inner_common(stz, x, t0, w0, 1/T0**2, re-x, H), stz, x, t0, w0, k-x, H)
cmn = {n: sp.expand(z) for n, z in cmn.items()}
fe = {n: sp.expand(z) for n, z in inner_e(cmn, stz, x, t0, w0, k-x, H).items()}
C = stz['pi_b0'][0].subs(x, 0)-stz['pi_a01'][0].subs(x, 0)
fo = {n: sp.expand(z) for n, z in inner_o(stz, x, C, 1/x).items()}
lowzero('4a. r=0: s_j=O(r^2), s_j\'=O(r)', [[cmn[n]/x**2 for n in ('s0', 's1', 's2', 's3')], [0]+[cmn[n]/x for n in ('s0p', 's1p', 's2p')], [0, 0, cmn['s3p']/x]])
lowzero('4b. r=0: fields e bounded, a11,b1=O(r), omega_0', [[fe[n] for n in ('a00', 'a01', 'b0', 'om')], [0, fe['a11']/x, fe['b1']/x, fe['a22']/x]])
lowzero('4c. r=0: omega(0)=om0', [[(fe['om']-om0)/x]])
for nm, f_ in (('e', fe), ('o', fo)):
    MM = form(cmn, f_, H)
    lowzero(f'4d. r=0: scaled 7-form set {nm} has no poles', congr(MM, cols_zero(1/x, 7)))
    lowzero(f'4e. r=0: scaled 5-form set {nm} has no poles', congr(MM, cols_zero(1/x, 5)))
# r=k-, x=r-k
f_, g_ = bess(J, 8, k)
gx = sp.expand(g_/x); iv = sp.series(1/gx, x, 0, 7).removeO()
tk = trunc(sp.expand((f_-J)/x)*iv, 6); irk = sum((-1)**i*x**i/k**(i+1) for i in range(9))
wk = trunc(irk - f_*iv/x, 6)
s, g, be = sp.symbols('s g beta'); aa = 2/k-3*g
iT = sp.Symbol('iT2')
stk = {n: cubic(n, []) for n in names+pin}
stk['i_s0'] = cubic('i_s0', [(s-k**2*iT)/k**4]); stk['i_om'] = cubic('i_om', [g]); stk['i_b0'] = cubic('i_b0', [be])
stk['i_n3'] = cubic('i_n3', [-g/k**2]); stk['i_o2'] = cubic('i_o2', [-be/k**2]); stk['i_n2'] = cubic('i_n2', [0]); stk['i_a22'] = cubic('i_a22', [aa/k])
stk['pi_om'] = cubic('pi_om', [-1, -g]); stk['pi_b0'] = cubic('pi_b0', [be]); stk['pi_a22'] = cubic('pi_a22', [aa/k])
stk['pi_b1'] = cubic('pi_b1', [-aa/2/k]); stk['pi_a11'] = cubic('pi_a11', [0]); stk['pi_a01'] = cubic('pi_a01', [s/2])
rk = k+x
def run_k(stored, e):
    rs_ = sp.Symbol('rr')
    c_ = inner_mult(inner_common(stored, rs_, tk, wk, iT, e, H), stored, rs_, tk, wk, -x, H)
    def conv(E):
        E = sp.expand(E); out = 0
        for m in range(-6, 14):
            cf = E.coeff(rs_, m)
            if cf != 0: out += cf*(rk**m if m >= 0 else irk**(-m))
        return sp.expand(out)
    c_ = {n: trunc(conv(z), 6) for n, z in c_.items()}
    fe_ = {n: trunc(conv(z), 5) for n, z in inner_e(c_, stored, rs_, tk, wk, -x, H).items()}
    Cc = sp.Symbol('C'); fo_ = {n: trunc(conv(z), 5) for n, z in inner_o(stored, rs_, Cc, 1/rs_).items()}
    return c_, fe_, fo_
ck, fek, fok = run_k(stk, sp.Integer(0))
zero_at = lambda nm, lst: lowzero(nm, [[sp.expand(z)/x for z in lst]])
zero_at("4f. r=k-: s0=s,s2=s3=1,s2'=0,om=-1,a01=s/2,a11=0,a22=a,b1=-a/2,o1=-s/2,n2=n3=0, n3'=-om'", [ck['s0']-s, ck['s1'], ck['s2']-1, ck['s3']-1, ck['s2p'], fek['om']+1, fok['om']+1, fek['a01']-s/2, fok['a01']-s/2, fek['a11'], fok['a11'], fek['a22']-aa, fok['a22']-aa, fek['b1']+aa/2, fok['b1']+aa/2, ck['o1']+s/2, ck['n2'], ck['n3'], sp.diff(ck['n3'], x)+fek['omp'], fek['omp']-fok['omp'], ck['o2']+fek['b0'], ck['o2']+fok['b0'], ck['o3']+fek['b1']+fek['omp']/2, ck['o3']+fok['b1']+fok['omp']/2])
def cong_k(cm_, fx_, block, full):
    c_ = dict(cm_); c_['ir'] = irk
    return [[z if isinstance(z, int) else trunc(z, 2) for z in row] for row in congr(form(c_, fx_, H), cols_k(1/x, block, full))]
lowzero('4g. r=k-: transformed 7-form set e (a deleted) has no poles', cong_k(ck, fek, 7, False))
lowzero('4g\'. r=k-: transformed full 7-form set e has no poles', cong_k(ck, fek, 7, True))
lowzero('4h. r=k-: transformed 7-form set o has no poles', cong_k(ck, fok, 7, True))
lowzero('4i. r=k-: transformed 5-form set e has no poles', cong_k(ck, fek, 5, None))
lowzero('4j. r=k-: transformed 5-form set o has no poles', cong_k(ck, fok, 5, None))
zero_at('4k. r=k: a22+2b1=0 set o (inner)', [fok['a22']+2*fok['b1']])
# r=k+
on = ['s0', 's2', 'o1', 'o2', 'o3', 'n2', 'n3', 'a00', 'a01', 'a11', 'a22', 'b0', 'b1', 'om']
eta, bp, al, ae, ao = sp.symbols('eta beta_p a_k a00e a00o'); aa2 = sp.Symbol('a')
so = {'o_'+n: cubic('o_'+n, []) for n in on}; so.update({'po_'+n: cubic('po_'+n, []) for n in ('a00', 'a01', 'a11', 'a22', 'b0', 'b1', 'om')})
S_ = lambda n, *z: so.__setitem__(n, cubic(n, list(z)))
S_('o_s0', s); S_('o_s2', 1, 0); S_('o_om', -1, eta); S_('po_om', -1, eta); S_('o_n3', 0, -eta); S_('o_n2', 0)
for q_ in ('o_', 'po_'):
    S_(q_+'a01', s/2); S_(q_+'a11', 0); S_(q_+'b0', bp); S_(q_+'a22', aa2); S_(q_+'b1', -aa2/2)
S_('o_o1', -s/2); S_('o_o2', -bp); S_('o_o3', aa2/2-eta/2)
co = outer_common(so, sp.Symbol('rr'), sp.Integer(0))
for pre in ('o_', 'po_'):
    fx_ = outer_set(so, pre)
    lowzero(f'4l. r=k+: transformed 7-form set {pre} no poles', cong_k(co, fx_, 7, True))
    lowzero(f'4m. r=k+: transformed 5-form set {pre} no poles', cong_k(co, fx_, 5, None))
# ---------- 5. tail r>=R0
tau, Ki = sp.symbols('tau Ki'); c1, omc = sp.symbols('c1 omc')
ct = dict(s0=tau, s0p=0, s1=0, s1p=0, s2=Ki, s2p=0, s3=Ki, s3p=0, o1=fn['o1'], o2=fn['o2'], o3=fn['o3'], n2=fn['n2'], n3=fn['n3'], ir=1/r)
ft = dict(a00=0, a00p=0, a01=c1/2, a01p=0, a11=0, a11p=0, a22=0, a22p=0, b0=c1/2, b1=0, om=omc, omp=0)
Mt = form(ct, ft, H); R0 = sp.Symbol('R0')
diff = {k_: sp.simplify(sp.sympify(z)) for k_, z in Mt.items()}
dep = {k_: z for k_, z in diff.items() if 1/r in sp.sympify(z).atoms(sp.Pow) or sp.sympify(z).subs({fn[n]: 0 for n in ('o1','o2','o3','n2','n3')}).has(r)}
exp = {('v','v'): tau*(1-1/r**2), ('p','p'): Ki*(1-1/r**2)+c1-1, ('q','q'): Ki*(1-1/r**2)+c1-1}
print('tail entries depending on r:', dep)
chk('5. tail: r occurs only in v^2,p^2,q^2, nondecreasing in r (tau,Kinf>0), so R0 is the worst point', [dep[k_]-exp[k_] for k_ in exp]+[len(dep)-3])
print('ALL SYMBOLIC CHECKS PROVED' if ok_all else 'SOME SYMBOLIC CHECK FAILED')
