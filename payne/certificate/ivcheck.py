"""Verifier.  Rigorous checker for certificate (227) on a slab dm<=d<=dp.   Method and proof: NOTES.md.
Written from the statement, no code shared with the solver.  Input: npz with dm, dp, KA2, PH, B0, b1, b2, C[19,N1,N2], rho, far=(tau,K,c1,om,cw).
Coordinates z=x-A, wall z1=-d.  h^2=g(r^2), g=1-(1-R)^2 P(R), R=r^2/KA2 (R<=1), g=1 (R>=1).   q=(m11,m12,m22, v,p1,p2, a0,a1,a2, b0,b1,b2), a=w1*y, b=w2*y.
CERTIFIED = for EVERY real d in [dm,dp], d>0, the fields satisfy (PW) with some s>0 on z1>-d and (w1),(w2),(w3) on z1=-d.
usage:  python ivcheck.py run FILE.. [s0=1e-7] [threads=8] [log=PATH] [dm=] [dp=]     (tests of the checker itself: ivtest.py)"""
import os, sys, time, json, hashlib
sys.dont_write_bytecode = True
for _q in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"): os.environ.setdefault(_q, "1")
import numpy as np
from math import comb
from fractions import Fraction as Fr
from numba import njit, prange, set_num_threads

FN = [(n, i, j) for n in ("S", "A1", "A2") for i, j in ((0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2))] + [("om", 0, 0)]
PAR = [(1 if (i == 2) == (j == 2) else -1) * (-1 if n == "A2" else 1) for n, i, j in FN[:18]] + [1]                      # parity in z2
PAIR = np.array([(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]); D1 = np.array([4, 0, 1]); D2 = np.array([5, 1, 2])        # d_1 y=(p1,m11,m12), d_2 y=(p2,m12,m22)
KI = np.array([(3+i, 6+j, 3+j, 6+i) for i, j in ((0, 1), (0, 2), (1, 2))] + [(3+i, 9+j, 3+j, 9+i) for i, j in ((0, 1), (0, 2), (1, 2))] + [(6+i, 9+j, 6+j, 9+i) for i, j in ((0, 1), (0, 2), (1, 2))])
BIN = np.array([[comb(n, k) for k in range(17)] for n in range(17)], float)                                                     # exact
U = 2.0**-53; NOPS = 2000; GAMMA = NOPS*U/(1 - NOPS*U)*1.01                                                                     # see NOTES: fewer than NOPS roundings on any path

# ------------------------------------------------------------------ exact part: the matrix of (PW) at one point, from the statement, any field type with + - * /
def pointF(z1, z2, val, dv1, dv2, inside, V, Qc, B0, zero=Fr(0)):
    """12x12 matrix (exact if the input is).  val, dv1, dv2: 19 values and derivatives of the TRUE fields (S01, S12 including the factor z1+d).  Qc: h^2 = r^2*sum Qc[j] r^(2j)"""
    F = [[zero]*12 for _ in range(12)]
    def add(p, q, x):
        F[p][q] += x
        if p != q: F[q][p] += x
    def form(p, q, x):                                                                                                          # adds x*q_p*q_q to the quadratic form
        if p == q: F[p][p] += x
        else: add(p, q, x/2)
    one = zero + 1; u = z1*z1 + z2*z2
    if inside: Q = sum(c*u**j for j, c in enumerate(Qc)); gu = sum((j + 1)*c*u**j for j, c in enumerate(Qc)); cV = Q*(1 - u); cW = B0*B0*Q; cH = 2*B0*gu; G = ((B0*Q*z1, B0*Q*z2), (-B0*Q*z2, B0*Q*z1))
    else: cV = V - 1; cW = one; cH = zero; G = ((one, zero), (zero, one))
    form(0, 0, one); form(2, 2, one); form(0, 2, 2*one); form(4, 4, -one); form(5, 5, -one)
    D = (tuple(D1), tuple(D2))
    for i in range(3):
        for l in range(3):
            k = [tuple(p) for p in PAIR].index((min(i, l), max(i, l))); S, S1, S2 = val[k], dv1[k], dv2[k]
            form(3+i, 3+l, -cV*S)
            for c, off in ((0, 6), (1, 9)):
                form(off+i, off+l, cW*S); form(off+i, 3+l, G[c][0]*S1 + G[c][1]*S2 + (cH*S if c == 0 else zero))
                for e in (0, 1): form(off+i, D[e][l], 2*G[c][e]*S)
            for e, dv in ((0, dv1), (1, dv2)): form(3+i, 3+l, dv[6+6*e+k]); form(3+i, D[e][l], 2*val[6+6*e+k])
    o, o1, o2 = val[18], dv1[18], dv2[18]; form(0, 2, 2*o); form(1, 1, -2*o); form(4, 2, o1); form(5, 1, -o1); form(4, 1, -o2); form(5, 0, o2)
    return F

def exact_pd(F, mu, s=Fr(0)):
    """exact LDL^T of F+sum mu K - s I over the rationals"""
    A = [list(r) for r in F]
    for l, (p, q, r, t) in enumerate(KI.tolist()): m = Fr(mu[l])/2; A[p][q] += m; A[q][p] += m; A[r][t] -= m; A[t][r] -= m
    n = len(A)
    for i in range(n): A[i][i] -= s
    for k in range(n):
        if A[k][k] <= 0: return False
        for i in range(k+1, n):
            f = A[i][k]/A[k][k]
            for j in range(k+1, n): A[i][j] -= f*A[k][j]
    return True

# ------------------------------------------------------------------ polynomials on a box as pairs (value, majorant), homogeneous form  sum P[i,j] t^i (1-t)^(m1-i) s^j (1-s)^(m2-j)
@njit(cache=False)
def conv(A, B):
    a1, a2, b1, b2 = A.shape[1], A.shape[2], B.shape[1], B.shape[2]; C = np.zeros((2, a1+b1-1, a2+b2-1))
    for c in range(2):
        for i in range(a1):
            for j in range(a2):
                x = A[c, i, j]
                if x != 0.:
                    for k in range(b1):
                        for l in range(b2): C[c, i+k, j+l] += x*B[c, k, l]
    return C
@njit(cache=False)
def one(e1, e2, x=1.):
    C = np.zeros((2, e1+1, e2+1))
    for i in range(e1+1):
        for j in range(e2+1): C[0, i, j] = x*BIN[e1, i]*BIN[e2, j]; C[1, i, j] = abs(C[0, i, j])
    return C
@njit(cache=False)
def acc(C, A, x=1.):
    for i in range(C.shape[1]):
        for j in range(C.shape[2]): C[0, i, j] += x*A[0, i, j]; C[1, i, j] += abs(x)*A[1, i, j]
@njit(cache=False)
def el(A, n1, n2):
    """same polynomial in bidegree (n1,n2)"""
    e1, e2 = n1+1-A.shape[1], n2+1-A.shape[2]
    return A if e1 == 0 and e2 == 0 else conv(A, one(e1, e2))

@njit(cache=False)
def blossom(k, i, al, be):
    """W[4,4] >= 0: Bernstein coefficients on [al,be] in the knot cell [k_i,k_i+1] from the four spline coefficients i-3..i (only sums, products, quotients of nonnegative numbers)"""
    W = np.zeros((4, 4)); d = np.zeros((4, 4))
    for m in range(4):
        for a in range(4):
            for b in range(4): d[a, b] = 1. if a == b else 0.
        for r in range(1, 4):
            x = be if r <= m else al
            for a in range(3, r-1, -1):
                j = i-3+a; den = k[j+4-r]-k[j]; w1 = (x-k[j])/den; w0 = (k[j+4-r]-x)/den
                for b in range(4): d[a, b] = w0*d[a-1, b] + w1*d[a, b]
        W[m] = d[3]
    return W

@njit(cache=False)
def local(C4, W1, W2):
    """b[2,19,4,4]: true Bernstein coefficients (value, majorant) of the 19 splines on the box"""
    b = np.zeros((2, 19, 4, 4))
    for f in range(19):
        for i in range(4):
            for j in range(4):
                v = 0.; m = 0.
                for a in range(4):
                    for c in range(4): w = W1[i, a]*W2[j, c]; v += w*C4[f, a, c]; m += w*abs(C4[f, a, c])
                b[0, f, i, j] = v; b[1, f, i, j] = m
    return b
@njit(cache=False)
def trip(b, f, h1, h2):
    """homogeneous arrays of f (3,3), d1 f (2,3), d2 f (3,2)"""
    P = np.zeros((2, 4, 4)); P1 = np.zeros((2, 3, 4)); P2 = np.zeros((2, 4, 3))
    for i in range(4):
        for j in range(4):
            P[0, i, j] = b[0, f, i, j]*BIN[3, i]*BIN[3, j]; P[1, i, j] = b[1, f, i, j]*BIN[3, i]*BIN[3, j]
            if i < 3: w = 3.*BIN[2, i]*BIN[3, j]/h1; P1[0, i, j] = w*(b[0, f, i+1, j]-b[0, f, i, j]); P1[1, i, j] = w*(b[1, f, i+1, j]+b[1, f, i, j])
            if j < 3: w = 3.*BIN[3, i]*BIN[2, j]/h2; P2[0, i, j] = w*(b[0, f, i, j+1]-b[0, f, i, j]); P2[1, i, j] = w*(b[1, f, i, j+1]+b[1, f, i, j])
    return P, P1, P2

@njit(cache=False)
def put(F, p, q, T, x=1.):
    """entry (p,q) and (q,p) += x*T"""
    for i in range(T.shape[1]):
        for j in range(T.shape[2]):
            k = i*T.shape[2]+j; F[0, k, p, q] += x*T[0, i, j]; F[1, k, p, q] += abs(x)*T[1, i, j]
            if p != q: F[0, k, q, p] += x*T[0, i, j]; F[1, k, q, p] += abs(x)*T[1, i, j]

@njit(cache=False)
def assemble(inside, a1, b1, a2, b2, ph0, ph1, mph, loc, Qc, B0, u0, u1):
    """control matrices F[2,(n1+1)(n2+1),12,12] (value, majorant) of the matrix of (PW) on [a1,b1]x[a2,b2]; factor z1+d of S01, S12 = ph0 (1-t)+ph1 t, majorant mph; its z1-derivative is 1"""
    nq = len(Qc)-1; Z1 = np.zeros((2, 2, 1)); Z1[0, 0, 0] = a1; Z1[0, 1, 0] = b1; Z2 = np.zeros((2, 1, 2)); Z2[0, 0, 0] = a2; Z2[0, 0, 1] = b2; PHI = np.zeros((2, 2, 1)); PHI[0, 0, 0] = ph0; PHI[0, 1, 0] = ph1
    for c in range(2): Z1[1, c, 0] = abs(Z1[0, c, 0]); Z2[1, 0, c] = abs(Z2[0, 0, c]); PHI[1, c, 0] = mph
    O10 = one(1, 0); r2 = el(conv(Z1, Z1), 2, 2).copy(); acc(r2, el(conv(Z2, Z2), 2, 2))
    if inside:
        n1, n2 = 2*nq+6, 2*nq+5; Q = one(2*nq, 2*nq, 0.); G = one(2*nq, 2*nq, 0.); pw = one(0, 0)
        for j in range(nq+1): e = el(pw, 2*nq, 2*nq); acc(Q, e, Qc[j]); acc(G, e, (j+1.)*Qc[j]); pw = conv(pw, r2)
        w = one(2, 2); acc(w, r2, -1.); cV = conv(Q, w); g1 = conv(Q, Z1); g2 = conv(Q, Z2); cw = B0*B0; ch = 2.*B0; cg = B0
    else:
        n1, n2 = 6, 5; w = one(2, 2, (u0+u1)/(u0*u1) - 1.); w[1] = one(2, 2, (u0+u1)/(u0*u1) + 1.)[1]; acc(w, r2, -1./(u0*u1)); cV = w                         # V-1 replaced by the chord
    nK = (n1+1)*(n2+1); F = np.zeros((2, nK, 12, 12)); h1, h2 = b1-a1, b2-a2
    for f in range(19):
        P, P1, P2 = trip(loc, f, h1, h2)
        if f < 6:
            i, l = PAIR[f]
            if f == 1 or f == 4: fh = conv(P, PHI); f1 = P.copy(); acc(f1, conv(P1, PHI)); f2 = conv(P2, PHI)
            else: fh = conv(P, O10); f1 = conv(P1, O10); f2 = conv(P2, O10)                                                      # (4,3), (3,3), (4,2)
            Tyy = conv(cV, fh)
            if inside:
                Tww = el(conv(Q, fh), n1, n2); Ta1 = el(conv(g1, fh), n1, n2); Ta2 = el(conv(g2, fh), n1, n2)
                Tay = el(conv(G, fh), n1, n2).copy(); Tby = el(conv(g2, f1), n1, n2).copy(); X1 = el(conv(g1, f1), n1, n2); X2 = el(conv(g2, f2), n1, n2); X3 = el(conv(g1, f2), n1, n2)
                for m in range(2):
                    for r in range(n1+1):
                        for t in range(n2+1):
                            sg = -1. if m == 0 else 1.
                            Tay[m, r, t] = .5*(ch*Tay[m, r, t] + cg*(X1[m, r, t] + X2[m, r, t])); Tby[m, r, t] = .5*cg*(X3[m, r, t] + sg*Tby[m, r, t])
            else: Tww = el(fh, n1, n2); Tay = .5*el(f1, n1, n2); Tby = .5*el(f2, n1, n2)
            put(F, 3+i, 3+l, Tyy, -1.)
            put(F, 6+i, 6+l, Tww, cw if inside else 1.); put(F, 9+i, 9+l, Tww, cw if inside else 1.)
            for tw in range(1 if i == l else 2):
                r, t = (i, l) if tw == 0 else (l, i)
                put(F, 6+r, 3+t, Tay); put(F, 9+r, 3+t, Tby)
                if inside: put(F, 6+r, D1[t], Ta1, cg); put(F, 6+r, D2[t], Ta2, cg); put(F, 9+r, D1[t], Ta2, -cg); put(F, 9+r, D2[t], Ta1, cg)
                else: put(F, 6+r, D1[t], Tww); put(F, 9+r, D2[t], Tww)
        elif f < 18:
            i, l = PAIR[f % 6]; T = el(P, n1, n2); first = f < 12; put(F, 3+i, 3+l, el(P1 if first else P2, n1, n2))
            for tw in range(1 if i == l else 2):
                r, t = (i, l) if tw == 0 else (l, i); e = D1[t] if first else D2[t]; put(F, 3+r, e, T, 2. if 3+r == e else 1.)
        else: T = el(P, n1, n2); T1 = el(P1, n1, n2); T2 = el(P2, n1, n2); put(F, 0, 2, T); put(F, 1, 1, T, -2.); put(F, 4, 2, T1, .5); put(F, 5, 1, T1, -.5); put(F, 4, 1, T2, -.5); put(F, 5, 0, T2, .5)
    for i in range(n1+1):
        for j in range(n2+1):
            k = i*(n2+1)+j; b = BIN[n1, i]*BIN[n2, j]
            for m in range(2):
                for p in range(12):
                    for q in range(12): F[m, k, p, q] /= b
                F[m, k, 0, 0] += 1.; F[m, k, 2, 2] += 1.; F[m, k, 0, 2] += 1.; F[m, k, 2, 0] += 1.; s = -1. if m == 0 else 1.; F[m, k, 4, 4] += s; F[m, k, 5, 5] += s
    return F, n1, n2

# ------------------------------------------------------------------ positive definiteness
@njit(cache=False)
def withmu(F, mu, M):
    for p in range(12):
        for q in range(12): M[p, q] = F[p, q]
    for l in range(9):
        x = .5*mu[l]; p, q, r, t = KI[l]; M[p, q] += x; M[q, p] += x; M[r, t] -= x; M[t, r] -= x
@njit(cache=False)
def chol(M, c, L):
    """floating Cholesky of M-c I; False if a pivot is not positive"""
    for j in range(12):
        s = M[j, j]-c
        for k in range(j): s -= L[j, k]*L[j, k]
        if not s > 0.: return False
        d = np.sqrt(s); L[j, j] = d
        for i in range(j+1, 12):
            s = M[i, j]
            for k in range(j): s -= L[i, k]*L[j, k]
            L[i, j] = s/d
    return True
@njit(cache=False)
def rigorous(F, Maj, mu, s0, M, L):
    """True => every matrix within the rounding radius of F, plus sum mu K, is >= s0 I"""
    withmu(F, mu, M); e = 0.; tr = 0.; am = 0.
    for l in range(9): am += abs(mu[l])
    for p in range(12):
        r = 0.
        for q in range(12): r += Maj[p, q]
        e = max(e, r); tr += abs(M[p, p])
    return chol(M, s0 + GAMMA*(e+am) + 1e-13*(tr+1.), L)                                                                       # Cholesky backward error <= 13u/(1-13u) tr < 2e-15 tr

@njit(cache=False)
def search(F, mu, frac, itmax=80):
    """floating point only: central path of max s, F+sum mu K >= s I.  Returns s (mu in place); stops when the gap is below frac*s"""
    M = np.zeros((12, 12)); L = np.zeros((12, 12)); Li = np.zeros((12, 12)); P = np.zeros((12, 12)); P2 = np.zeros((12, 12)); H = np.zeros((10, 10)); g = np.zeros(10)
    withmu(F, mu, M); s = 1e9
    for p in range(12):
        r = M[p, p]
        for q in range(12):
            if q != p: r -= abs(M[p, q])
        s = min(s, r)
    s -= .1; hi = 1e9
    for p in range(12): hi = min(hi, M[p, p])
    for _ in range(12):                                                                                                         # better start by bisection
        c = .5*(s+hi)
        if chol(M, c, L): s = c
        else: hi = c
    s -= .1*(hi-s) + 1e-2; t = 60.
    for it in range(itmax):
        withmu(F, mu, M)
        if not chol(M, s, L): return -9.
        for j in range(12):                                                                                                      # inverse of L
            Li[j, j] = 1./L[j, j]
            for i in range(j+1, 12):
                x = 0.
                for k in range(j, i): x -= L[i, k]*Li[k, j]
                Li[i, j] = x/L[i, i]
        for i in range(12):
            for j in range(i+1):
                x = 0.
                for k in range(i, 12): x += Li[k, i]*Li[k, j]
                P[i, j] = x; P[j, i] = x
        for i in range(12):
            for j in range(i+1):
                x = 0.
                for k in range(12): x += P[i, k]*P[k, j]
                P2[i, j] = x; P2[j, i] = x
        trp = 0.; hss = 0.
        for i in range(12): trp += P[i, i]; hss += P2[i, i]
        for l in range(9):
            p, q, r, o = KI[l]; g[l] = P[p, q]-P[r, o]; H[l, 9] = -(P2[p, q]-P2[r, o]); H[9, l] = H[l, 9]
            for m in range(l+1):
                a, b, c, d = KI[m]
                x = P[p, a]*P[q, b]+P[p, b]*P[q, a] - P[p, c]*P[q, d]-P[p, d]*P[q, c] - P[r, a]*P[o, b]-P[r, b]*P[o, a] + P[r, c]*P[o, d]+P[r, d]*P[o, c]
                H[l, m] = .5*x; H[m, l] = .5*x
        H[9, 9] = hss; g[9] = t-trp
        dx = np.linalg.solve(H, g); dec = 0.
        for l in range(10): dec += dx[l]*g[l]
        dec = np.sqrt(max(dec, 0.)); st = 1. if dec < .25 else 1./(1.+dec)
        for l in range(9): mu[l] += st*dx[l]
        s += st*dx[9]
        if dec < .5:
            gap = 12./t*1.7
            if s > 0. and gap < frac*s: break
            if s+gap < 0. or gap < 1e-9: break
            t *= 6. if dec < .25 else 3.
    return s

@njit(cache=False)
def test_net(F, n1, n2, mu0, s0, cnt):
    """all control matrices positive definite (>= s0), each with its own multipliers.  Starting guess: bilinear interpolation of centred multipliers at the four corners"""
    mc = np.zeros((4, 9)); M = np.zeros((12, 12)); L = np.zeros((12, 12)); mu = np.zeros(9)
    for c, k in enumerate((0, n2, n1*(n2+1), (n1+1)*(n2+1)-1)):
        mc[c] = mu0 if c == 0 else mc[c-1]; s = search(F[0, k], mc[c], .7); cnt[2] += 1
        if s < s0: return False
    for i in range(n1+1):
        for j in range(n2+1):
            x, y, k = i/n1, j/n2, i*(n2+1)+j; cnt[1] += 1
            for l in range(9): mu[l] = (1-x)*((1-y)*mc[0, l]+y*mc[1, l]) + x*((1-y)*mc[2, l]+y*mc[3, l])
            if rigorous(F[0, k], F[1, k], mu, s0, M, L): continue
            s = search(F[0, k], mu, .7); cnt[2] += 1
            if s < s0 or not rigorous(F[0, k], F[1, k], mu, s0, M, L): return False
    mu0[:] = .25*(mc[0]+mc[1]+mc[2]+mc[3]); return True

@njit(cache=False)
def test_box(a1, b1, a2, b2, i1, i2, k1, k2, C, dm, dp, KA2, Qc, B0, s0, mus, cnt):
    """whole box, both ends of d, both formulas where needed.  0 = proved"""
    C4 = C[:, i1-3:i1+1, i2-3:i2+1]; loc = local(C4, blossom(k1, i1, a1, b1), blossom(k2, i2, a2, b2))
    lo1 = 0. if a1 <= 0. <= b1 else min(abs(a1), abs(b1)); lo2 = 0. if a2 <= 0. <= b2 else min(abs(a2), abs(b2)); hi1 = max(abs(a1), abs(b1)); hi2 = max(abs(a2), abs(b2))
    rlo = (lo1*lo1+lo2*lo2)*(1-1e-14); rhi = (hi1*hi1+hi2*hi2)*(1+1e-14)
    for reg in range(2):
        if reg == 0 and rlo > KA2 or reg == 1 and rhi < KA2: continue
        u0 = max(rlo, KA2); u1 = max(rhi, u0*(1+1e-9))
        for e in range(2):
            strip = b1 <= -dm; d = dp if e == 1 else dm; p0, p1, mp = (0., 0., 0.) if strip and e == 0 else (a1+d, b1+d, max(abs(a1), abs(b1))+abs(d))
            F, n1, n2 = assemble(reg == 0, a1, b1, a2, b2, p0, p1, mp, loc, Qc, B0, u0, u1)
            if not test_net(F, n1, n2, mus[reg, e], s0, cnt): return 1+2*reg+e
    return 0

@njit(cache=False)
def run_start(st, k1, k2, C, dm, dp, KA2, Qc, B0, s0, minw, maxbox, cnt, bad):
    """bisection of one start box, longer side first.  cnt=(boxes, control matrices, searches, tests, deepest level, area proved)"""
    stack = np.zeros((400, 5)); stack[0, :4] = st[:4]; n = 1; i1, i2 = int(st[4]), int(st[5]); mus = np.zeros((2, 2, 9))
    while n > 0:
        n -= 1; a1, b1, a2, b2, lev = stack[n]; cnt[3] += 1; r = test_box(a1, b1, a2, b2, i1, i2, k1, k2, C, dm, dp, KA2, Qc, B0, s0, mus, cnt)
        if r == 0: cnt[0] += 1; cnt[4] = max(cnt[4], lev); cnt[5] += (b1-a1)*(b2-a2); continue
        if max(b1-a1, b2-a2) < minw or cnt[0] > maxbox: bad[0] = 1; bad[1:5] = np.array([a1, b1, a2, b2]); bad[5] = r; return False
        if b1-a1 >= b2-a2: m = .5*(a1+b1); stack[n, :] = np.array([a1, m, a2, b2, lev+1]); stack[n+1, :] = np.array([m, b1, a2, b2, lev+1])
        else: m = .5*(a2+b2); stack[n, :] = np.array([a1, b1, a2, m, lev+1]); stack[n+1, :] = np.array([a1, b1, m, b2, lev+1])
        n += 2
    return True
@njit(parallel=True, cache=False)
def run_all(starts, k1, k2, C, dm, dp, KA2, Qc, B0, s0, minw, maxbox, cnt, bad, ok):
    for q in prange(len(starts)): ok[q] = run_start(starts[q], k1, k2, C, dm, dp, KA2, Qc, B0, s0, minw, maxbox, cnt[q], bad[q])

# ------------------------------------------------------------------ input, exact conditions, wall, far field
class Cert:
    def __init__(s, fn, **ch):
        f = np.load(fn, allow_pickle=False); s.name = os.path.basename(fn); s.sha = hashlib.sha256(open(fn, "rb").read()).hexdigest(); g = {k: np.array(f[k], float) for k in f.files if k != "fmt"}; g.update(ch)
        s.dm, s.dp, s.KA2, s.B0 = [float(g[k]) for k in ("dm", "dp", "KA2", "B0")]; s.b1, s.b2, s.C, s.rho, s.far, s.PH = [np.array(g[k], float) for k in ("b1", "b2", "C", "rho", "far", "PH")]
        s.k1 = np.r_[[s.b1[0]]*3, s.b1, [s.b1[-1]]*3]; s.k2 = np.r_[[-s.b2[-1]]*3, -s.b2[:0:-1], s.b2, [s.b2[-1]]*3]; s.k0 = np.r_[[s.b2[0]]*3, s.b2, [s.b2[-1]]*3]
        K = Fr(s.KA2); P = [Fr(x) for x in s.PH]; g = [Fr(0)]*(len(P)+2)                                                        # g(R)=1-(1-R)^2 P(R), exact
        for j, c in enumerate(P):
            for m, x in enumerate((1, -2, 1)): g[j+m] -= c*x
        g[0] += 1; s.g = g; s.Qx = [g[j+1]/K**(j+1) for j in range(len(g)-1)]; s.Q = np.array([float(x) for x in s.Qx])                                 # h^2=r^2 sum Q_j r^(2j)
        tau, KK, c1, om, cw = s.far; s.const = np.zeros(19); s.const[[0, 3, 5]] = tau, KK, KK; s.const[[7, 14]] = c1/2, c1/2; s.const[[6, 9, 11]] = cw; s.const[18] = om
    def exact_conditions(s):
        """conditions that hold or fail exactly; returns the list of failures"""
        N1, N2 = len(s.k1)-4, len(s.k2)-4; R = []; c = lambda n, t: R.append(n) if not t else None
        c("shape", s.C.shape == (19, N1, N2) and s.rho.shape == (len(s.k0)-4,) and np.isfinite(s.C).all() and np.isfinite(s.rho).all()); c("breaks", (np.diff(s.b1) > 0).all() and (np.diff(s.b2) > 0).all() and s.b2[0] == 0)
        c("slab", 0 <= s.dm <= s.dp and s.b1[0] <= -s.dp); c("far edge", s.b1[-1] > 0 and min(Fr(s.b1[-1])**2, Fr(s.b2[-1])**2) >= Fr(s.KA2))
        c("parity", all(np.array_equal(s.C[f, :, ::-1], PAR[f]*s.C[f]) for f in range(19))); c("edge constants", all((s.C[f, -1] == s.const[f]).all() and (s.C[f, :, -1] == s.const[f]).all() for f in range(19)))
        c("c1/2 exact", Fr(float(s.const[7]))*2 == Fr(float(s.far[2])))
        c("h: g(0)=0", s.g[0] == 0)                                                                                              # g(1)=1, g'(1)=0 hold by the form of g
        q = [s.g[j+1] for j in range(len(s.g)-1)]; n = 64; lo = min(sum(min(x*Fr(i, n)**j, x*Fr(i+1, n)**j) for j, x in enumerate(q)) for i in range(n)); c("h>0", lo > 0)      # g/R>0 on [0,1]
        return R
    # exact evaluation (rationals): Cox-de Boor by blossoming, own implementation, used in the tests and for the wall
    @staticmethod
    def bernx(k, i, al, be):
        W = []
        for m in range(4):
            d = [[Fr(int(a == b)) for b in range(4)] for a in range(4)]
            for r in range(1, 4):
                x = be if r <= m else al
                for a in range(3, r-1, -1): j = i-3+a; lo, hi = Fr(k[j]), Fr(k[j+4-r]); d[a] = [((hi-x)*d[a-1][b] + (x-lo)*d[a][b])/(hi-lo) for b in range(4)]
            W.append(d[3])
        return W
    def cell(s, k, x): return int(min(np.searchsorted(k, float(x), side="right")-1, len(k)-5))
    def exact_fields(s, z1, z2, d):
        """true fields and derivatives at a rational point inside the box (S01, S12 with factor z1+d)"""
        def row(k, x):
            i = s.cell(k, x); d0 = [[Fr(int(a == b)) for b in range(4)] for a in range(4)]; out = []                             # de Boor for the value, difference formula for the derivative
            v = [list(r) for r in d0]
            for r in range(1, 4):
                for a in range(3, r-1, -1): j = i-3+a; lo, hi = Fr(k[j]), Fr(k[j+4-r]); v[a] = [((hi-x)*v[a-1][b] + (x-lo)*v[a][b])/(hi-lo) for b in range(4)]
            w = [None]*4
            for a in range(1, 4): j = i-3+a; w[a] = [3*(d0[a][b]-d0[a-1][b])/(Fr(k[j+3])-Fr(k[j])) for b in range(4)]
            for r in range(1, 3):
                for a in range(3, r, -1): j = i-3+a; lo, hi = Fr(k[j]), Fr(k[j+3-r]); w[a] = [((hi-x)*w[a-1][b] + (x-lo)*w[a][b])/(hi-lo) for b in range(4)]
            return i, v[3], w[3]
        i, v1, w1 = row(s.k1, z1); j, v2, w2 = row(s.k2, z2); T = lambda f, a, b: sum(a[p]*sum(b[q]*Fr(float(s.C[f, i-3+p, j-3+q])) for q in range(4)) for p in range(4))
        V, V1, V2 = [[T(f, *ab) for f in range(19)] for ab in ((v1, v2), (w1, v2), (v1, w2))]; ph = z1+d
        for f in (1, 4): V[f], V1[f], V2[f] = ph*V[f], V[f]+ph*V1[f], ph*V2[f]
        return V, V1, V2
    def far_test(s):
        """one matrix at V=1/KA2 >= 1/r^2; exact"""
        c = [Fr(float(x)) for x in s.const]; o = [Fr(0)]*19; F = pointF(Fr(0), Fr(0), c, o, o, False, 1/Fr(s.KA2), s.Qx, Fr(s.B0)); mu = np.zeros(9); sl = search(np.array([[float(x) for x in r] for r in F]), mu, .5)
        ok = exact_pd(F, [round(float(m)*2**20)/2**20 for m in mu]) and c[0] > 0 and c[3] > 0 and c[6] > 0 and c[9] > 0 and c[11] > 0 and s.rho[-1] == 0; return bool(ok), float(sl)
    def wall_test(s, maxbox=20000):
        """(w1) a11>0 and (w2) on z1 in [-dp,-dm], 0<=t<=X2: Bernstein coefficients on boxes, all in rational arithmetic.  For t<0: parity.  For t>X2: constants (far_test)"""
        cuts = sorted({Fr(-s.dp), Fr(-s.dm)} | {Fr(float(x)) for x in s.b1 if -s.dp < x < -s.dm}); st = [(cuts[i], cuts[i+1], Fr(float(s.b2[j])), Fr(float(s.b2[j+1]))) for i in range(max(len(cuts)-1, 1)) for j in range(len(s.b2)-1)] if len(cuts) > 1 else [(cuts[0], cuts[0], Fr(float(s.b2[j])), Fr(float(s.b2[j+1]))) for j in range(len(s.b2)-1)]
        n = 0; low = [None, None]; pos = []
        while st:
            a1, b1, a2, b2 = st.pop(); i, j, l = s.cell(s.k1, (a1+b1)/2), s.cell(s.k2, (a2+b2)/2), s.cell(s.k0, (a2+b2)/2); W1, W2, W0 = s.bernx(s.k1, i, a1, b1), s.bernx(s.k2, j, a2, b2), s.bernx(s.k0, l, a2, b2)
            T = lambda f: [[sum(W1[p][a]*W2[q][b]*Fr(float(s.C[f, i-3+a, j-3+b])) for a in range(4) for b in range(4)) for q in range(4)] for p in range(4)]
            a11, a22, a02, a00 = T(9), T(11), T(8), T(6); rh = [sum(W0[q][b]*Fr(float(s.rho[l-3+b])) for b in range(4)) for q in range(4)]; dr = [3*(rh[q+1]-rh[q])/(b2-a2) for q in range(3)]; r1 = [dr[0], (dr[0]+2*dr[1])/3, (2*dr[1]+dr[2])/3, dr[2]]
            M = [(a22[p][q], a02[p][q]+rh[q], a00[p][q]+r1[q]) for p in range(4) for q in range(4)]; w1 = min(x for r in a11 for x in r); good = w1 > 0 and all(x > 0 and y > 0 and x*y > c*c for x, c, y in M); n += 1
            if good: low[0] = w1 if low[0] is None else min(low[0], w1); e = min(float((x+y)/2) - np.hypot(float((x-y)/2), float(c)) for x, c, y in M); low[1] = e if low[1] is None else min(low[1], e); continue
            if n > maxbox or b2-a2 < Fr(1, 2**14): return False, n, [float(x) for x in (a1, b1, a2, b2)], [float(w1), min(float((x+y)/2) - np.hypot(float((x-y)/2), float(c)) for x, c, y in M)]
            if b1-a1 > b2-a2: m = (a1+b1)/2; st += [(a1, m, a2, b2), (m, b1, a2, b2)]
            else: m = (a2+b2)/2; st += [(a1, b1, a2, m), (a1, b1, m, b2)]
        return True, n, [float(low[0]), float(low[1])], None
    def starts(s):
        """tiling of [-dp,X1]x[0,X2] by spline cells, cut at z1=-dp and z1=-dm"""
        c1 = sorted({-s.dp, -s.dm} | {float(x) for x in s.b1 if x > -s.dp}); o = []
        for a, b in zip(c1[:-1], c1[1:]):
            for c, d in zip(s.b2[:-1], s.b2[1:]): o.append((a, b, c, d, s.cell(s.k1, (Fr(a)+Fr(b))/2), s.cell(s.k2, (Fr(float(c))+Fr(float(d)))/2)))
        return np.array(o)
    def run(s, s0=1e-7, minw=2.0**-9, maxbox=200000, threads=8):
        set_num_threads(threads); st = s.starts(); cnt = np.zeros((len(st), 6)); bad = np.zeros((len(st), 6)); ok = np.zeros(len(st), bool); t = time.time(); run_all(st, s.k1, s.k2, s.C, s.dm, s.dp, s.KA2, s.Q, s.B0, s0, minw, maxbox, cnt, bad, ok)
        area = sum(Fr(float(x)) for x in cnt[:, 5]) == (Fr(float(s.b1[-1]))+Fr(s.dp))*Fr(float(s.b2[-1]))                                  # exact: the boxes tile [-dp,X1]x[0,X2]
        return dict(pd=bool(ok.all()) and area, tiling=area, start=len(st), boxes=int(cnt[:, 0].sum()), matrices=int(cnt[:, 1].sum()), searches=int(cnt[:, 2].sum()), tests=int(cnt[:, 3].sum()), level=int(cnt[:, 4].max()), sec=round(time.time()-t, 2), bad=[[float(x) for x in b] for b in bad[~ok][:4]])

def certify(fn, s0=1e-7, threads=8, quiet=False, **kw):
    c = Cert(fn, **kw); t = time.time(); r = dict(file=c.name, sha256=c.sha, checker=hashlib.sha256(open(os.path.abspath(__file__), "rb").read()).hexdigest()[:16], dm=c.dm, dp=c.dp, s0=s0, exact=c.exact_conditions()); r["far"] = c.far_test(); r["wall"] = c.wall_test(); r["t_wall"] = round(time.time()-t, 2)
    if not r["exact"]: r.update(c.run(s0, threads=threads))
    r["CERTIFIED"] = bool(not r["exact"] and r["far"][0] and r["wall"][0] and r.get("pd", False)); r["threads"] = threads
    if not quiet: print(json.dumps(r))
    return r

if __name__ == "__main__":
    a = sys.argv[1:]; o = dict(x.split("=", 1) for x in a[1:] if "=" in x); fs = [x for x in a[1:] if "=" not in x]
    if a[0] == "run":
        for fn in fs:
            r = certify(fn, float(o.get("s0", 1e-7)), int(o.get("threads", 8)), **({"dm": float(o["dm"])} if "dm" in o else {}), **({"dp": float(o["dp"])} if "dp" in o else {}))
            if "log" in o: open(o["log"], "a", encoding="utf-8").write(json.dumps(dict(r, time=time.strftime("%Y-%m-%d %H:%M:%S"))) + "\n")
