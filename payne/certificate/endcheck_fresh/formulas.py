"""Ring-agnostic formulas (used BOTH by the ball-arithmetic checker and by the sympy proofs).
Everything written from parts-CD.md by the blind checker; no author program was seen.
st[name] = (f, f')  with ' = d/dr."""

def inner_common(st, r, t, w, iT2, e, half):
    """region r<k. iT2 = 1/T0^2, e = max(r_e-r,0) (e'=-1 where e!=0), half = exact 1/2."""
    s0h, s0hp = st['i_s0']; s1h, s1hp = st['i_s1']; s3h, s3hp = st['i_s3']
    o2h, _ = st['i_o2']; n2h, _ = st['i_n2']; n3h, _ = st['i_n3']
    ir = 1 / r
    tp = w * t - 1
    wp = w * w - w * ir + 1 - ir * ir
    r2 = r * r; r3 = r2 * r; r4 = r2 * r2; e2 = e * e
    s0 = r4 * s0h + r2 * iT2
    s0p = 4 * r3 * s0h + r4 * s0hp + 2 * r * iT2
    s1 = r3 * e2 * s1h
    s1p = 3 * r2 * e2 * s1h - 2 * r3 * e * s1h + r3 * e2 * s1hp
    s2 = 1 + 2 * t * s1 - t * t * s0
    s2p = 2 * tp * s1 + 2 * t * s1p - 2 * t * tp * s0 - t * t * s0p
    s3 = s2 + r2 * e2 * s3h
    s3p = s2p + 2 * r * e2 * s3h - 2 * r2 * e * s3h + r2 * e2 * s3hp
    o2 = r2 * o2h
    n2 = r3 * n2h
    return dict(s0=s0, s0p=s0p, s1=s1, s1p=s1p, s2=s2, s2p=s2p, s3=s3, s3p=s3p, o2=o2, n2=n2,
                tp=tp, wp=wp, ir=ir)

def inner_mult(cm, st, r, t, w, delta, half):
    n3 = r * r * delta * st['i_n3'][0]
    cm['n3'] = n3
    cm['o1'] = (w * t - 1) * cm['s0'] + half * (t * cm['s0p'] - cm['s1p'])
    cm['o3'] = half * cm['ir'] * (cm['s2'] + cm['s3'] - t * cm['s1']) + t * cm['o2'] + w * (n3 - t * cm['n2'])
    return cm

def inner_e(cm, st, r, t, w, delta, half):
    ir, tp, wp = cm['ir'], cm['tp'], cm['wp']
    s0, s0p, s1, s1p = cm['s0'], cm['s0p'], cm['s1'], cm['s1p']
    oh, ohp = st['i_om']
    om = -1 + delta * oh; omp = delta * ohp - oh
    a00 = r * st['i_a00'][0]; a00p = st['i_a00'][0] + r * st['i_a00'][1]
    a22 = r * st['i_a22'][0]; a22p = st['i_a22'][0] + r * st['i_a22'][1]
    b0 = st['i_b0'][0]
    a01 = t * a00 + w * (t * s0 - s1)
    a01p = tp * a00 + t * a00p + wp * (t * s0 - s1) + w * (tp * s0 + t * s0p - s1p)
    a11 = 2 * t * a01 - t * t * a00 - (1 + om) * ir
    a11p = 2 * tp * a01 + 2 * t * a01p - 2 * t * tp * a00 - t * t * a00p - omp * ir + (1 + om) * ir * ir
    b1 = w * (1 + om) - ir + t * b0 - half * omp
    return dict(a00=a00, a00p=a00p, a01=a01, a01p=a01p, a11=a11, a11p=a11p, a22=a22, a22p=a22p,
                b0=b0, b1=b1, om=om, omp=omp)

def inner_o(st, r, C, ir):
    g = lambda n: st['pi_' + n]
    m = lambda n: (r * g(n)[0], g(n)[0] + r * g(n)[1])
    a00, a00p = m('a00'); a11, a11p = m('a11'); a22, a22p = m('a22')
    return dict(a00=C * ir + a00, a00p=a00p - C * ir * ir, a01=g('a01')[0], a01p=g('a01')[1],
                a11=a11, a11p=a11p, a22=a22, a22p=a22p, b0=g('b0')[0], b1=r * g('b1')[0],
                om=g('om')[0], omp=g('om')[1])

def outer_common(st, r, zero):
    g = lambda n: st['o_' + n]
    return dict(s0=g('s0')[0], s0p=g('s0')[1], s1=zero, s1p=zero, s2=g('s2')[0], s2p=g('s2')[1],
                s3=g('s2')[0], s3p=g('s2')[1], o1=g('o1')[0], o2=g('o2')[0], o3=g('o3')[0],
                n2=g('n2')[0], n3=g('n3')[0], ir=1 / r)

def outer_set(st, pre):
    d = {}
    for n in ('a00', 'a01', 'a11', 'a22', 'om'):
        d[n], d[n + 'p'] = st[pre + n]
    d['b0'] = st[pre + 'b0'][0]; d['b1'] = st[pre + 'b1'][0]
    return d

V7 = ['v', 'p', 'a', 'c', 'al', 'be', 'ta']
V5 = ['q', 'b', 'ka', 'mu', 'nu']

def form(cm, fx, half):
    """coefficients of F (full cross coefficient halved): dict {(x,y): M_xy}. Follows D4 literally."""
    ir = cm['ir']; Vm1 = ir * ir - 1
    s0, s0p, s1, s1p, s2, s2p, s3, s3p = (cm[n] for n in ('s0', 's0p', 's1', 's1p', 's2', 's2p', 's3', 's3p'))
    o1, o2, o3, n2, n3 = (cm[n] for n in ('o1', 'o2', 'o3', 'n2', 'n3'))
    f = fx; h = half
    d23 = (s2 - s3) * ir
    M = {
     ('v','v'): f['a00p'] + f['a00'] * ir - Vm1 * s0,
     ('p','p'): 2 * f['a01'] + f['a11p'] + (f['a11'] - 2 * f['b1']) * ir - 1 - Vm1 * s2,
     ('q','q'): 2 * f['b0'] + f['a22p'] + (f['a22'] + 2 * f['b1']) * ir - 1 - Vm1 * s3,
     ('v','p'): f['a00'] + f['a01p'] + (f['a01'] - f['b0']) * ir - Vm1 * s1,
     ('a','a'): 1 + 0 * s0, ('c','c'): 1 + 0 * s0, ('a','c'): 1 + f['om'], ('b','b'): -2 * f['om'],
     ('v','a'): f['a01'], ('v','c'): f['b0'], ('p','a'): f['a11'], ('p','c'): f['b1'] + h * f['omp'],
     ('q','b'): f['a22'] + f['b1'] - h * f['omp'],
     ('al','al'): s0, ('be','be'): s2, ('al','be'): s1, ('ta','ta'): s3,
     ('mu','mu'): s0, ('nu','nu'): s2, ('mu','nu'): s1, ('ka','ka'): s3,
     ('v','al'): h * s0p, ('p','al'): h * s1p + s0 + o1, ('a','al'): s1,
     ('v','be'): h * s1p - o1, ('p','be'): h * s2p + s1, ('a','be'): s2,
     ('q','ka'): h * s3p, ('b','ka'): s3,
     ('q','mu'): s0 + h * s1 * ir + o2, ('b','mu'): s1,
     ('q','nu'): s1 + h * d23 + o3, ('b','nu'): s2,
     ('v','ta'): h * s1 * ir - o2, ('p','ta'): h * d23 - o3, ('c','ta'): s3,
     ('al','ta'): n2, ('ka','mu'): -n2, ('be','ta'): n3, ('ka','nu'): -n3,
    }
    return M

def entry(M, x, y):
    if (x, y) in M: return M[(x, y)]
    return M.get((y, x), 0)

def congr(M, cols):
    """cols: list of dict var->coefficient. returns T^t M T as nested list"""
    n = len(cols); out = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            s = 0
            for x, cx in cols[i].items():
                for y, cy in cols[j].items():
                    m = entry(M, x, y)
                    if isinstance(m, int) and m == 0: continue
                    s = s + m * cx * cy
            out[i][j] = out[j][i] = s
    return out

def cols_zero(xi, block, drop=None):
    """r->0: columns scaled by xi=1/x for the w-variables"""
    vs = V7 if block == 7 else V5
    big = ('al', 'be', 'ta', 'mu', 'nu', 'ka')
    return [{v: (xi if v in big else 1)} for v in vs if v != drop]

def cols_k(xi, block, full):
    """r->k: null directions divided by x. full=False: coordinate a deleted (set e, r<k)"""
    if block == 5:
        return [{'b': xi, 'ka': -xi, 'nu': -xi}, {'q': 1}, {'ka': 1}, {'mu': 1}, {'nu': 1}]
    c = [{'c': xi, 'ta': -xi}, {'v': 1}, {'p': 1}, {'al': 1}, {'be': 1}, {'ta': 1}]
    return ([{'a': xi, 'be': -xi}] + c) if full else c
