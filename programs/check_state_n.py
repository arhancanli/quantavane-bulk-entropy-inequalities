"""Theorem 9 from the state to the boundary for n = 5, 6, 7, 8, written separately from check_five_or_more.py (other
coordinates: the toric inequality in the form of arXiv:2309.15145, eq. (4), with cyclic arcs of regions B_j; e_c of the paper is B_j with 2j = c).
State: GHZ + every table of the family F once + W Bell pairs between each free site and each of its three legs (in place of the edges of weight W).
1 star tables from ranks of Reed-Solomon generator matrices over F_p; 2 for every pair of sites the united GHZ table is written as an exact rational
combination of united tables of F, all coefficients > -1, and half Bell pairs of partners, checked on every region; so every grouping of S is an RT table;
3 the boundary table is the minimum over ALL sets of sites with glue edges of finite weight; the toric inequality has the value -1; 4 for n = 5
also all eight classes of five-party facets for all 6^7 maps of the sites. Controls: the state without GHZ, and GHZ alone.
usage: python3 check_state_n.py [n ...]      needs numpy and python-flint"""
import sys, itertools, math, json
from fractions import Fraction
import numpy as np, flint
Q61 = (1 << 61) - 1; bad = 0
def check(ok, text):
    global bad
    if not ok: bad += 1
    print(('ok      ' if ok else 'FAILED  ') + text, flush=True)
def star(nn, w):
    X = np.arange(1 << nn, dtype=np.int64); a = sum(x * ((X >> v) & 1) for v, x in w.items()); return np.minimum(a, sum(w.values()) - a)
def rk(rows, p):
    M = [r[:] for r in rows]; r = 0
    for c in range(len(M[0]) if M else 0):
        q = next((i for i in range(r, len(M)) if M[i][c] % p), None)
        if q is None: continue
        M[r], M[q] = M[q], M[r]; iv = pow(M[r][c], p - 2, p); M[r] = [x * iv % p for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] % p: f = M[i][c]; M[i] = [(x - f * y) % p for x, y in zip(M[i], M[r])]
        r += 1
        if r == len(M): break
    return r
def run(n):
    s = 1 if n % 2 else 2; N = n - 1 - s; k = N // 2; nl = N + 3; nn = nl + s; full = (1 << nn) - 1; lm = (1 << nl) - 1
    A = lambda i, l: sum(1 << ((i + t) % 3) for t in range(l)); B = lambda j, l: sum(1 << (3 + (j + t) % N) for t in range(l))
    law = [t for i in range(3) for j in range(N) for t in ((1, A(i, 2) | B(j, k)), (-1, A(i, 1) | B(j, k)))] + [(-1, 7)]
    legs = [(0, 1, 3), (0, 3, 4)][:s]; partners = [(nl, 2), (nl + 1, 3 + (N + 1) // 2)][:s]
    # the free sites follow the minimum over the Bell pairs alone
    bell = sum(star(nn, {nl + i: 1, l: 1}) for i in range(s) for l in legs[i]); jm = []
    for X in range(1 << nl):
        v = [int(bell[X | C << nl]) for C in range(1 << s)]; assert v.count(min(v)) == 1; jm.append(X | v.index(min(v)) << nl)
    T = lambda H: sum(c * int(H[x]) for c, x in law); J = lambda S: sum(c * int(S[jm[x]]) for c, x in law)
    p = next(q for q in range(2 * n, 99) if all(q % d for d in range(2, q))); code = {}
    for t in range(2, nn):
        w = 2 * t - 1; assert w <= p + 1; cols = [[pow(x, a, p) for a in range(t - 1)] for x in range(min(w, p))] + ([[0] * (t - 2) + [1]] if w == p + 1 else [])
        site = [0] * (t - 1) + list(range(1, t + 1)); tab = []
        for X in range(1 << (t + 1)):
            In = [c for c, v in zip(cols, site) if X >> v & 1]; Out = [c for c, v in zip(cols, site) if not X >> v & 1]
            tab.append(rk(In, p) + rk(Out, p) - (t - 1) if In and Out else 0)
        code[t] = np.array(tab); assert (code[t] == star(t + 1, {0: t - 1, **{i: 1 for i in range(1, t + 1)}})).all()
    U = np.arange(1 << nn, dtype=np.int64)
    def codestar(Y, c):
        y = (U >> c) & 1
        for i, v in enumerate(Y): y = y | (((U >> v) & 1) << (i + 1))
        return code[len(Y)][y]
    fam = []; size = 0; okb = True
    for x, y in itertools.combinations(range(nn), 2):
        S = star(nn, {x: 1, y: 1}); v = J(S); okb &= v == (2 if (y, x) in partners or (x, y) in partners else 0)
        if v == 0: fam.append(S); size += 2
    for c in range(nn):
        for r in range(2, nn):
            for Y in itertools.combinations([v for v in range(nn) if v != c], r):
                S = codestar(Y, c); v = J(S); okb &= v >= 0
                if v == 0: fam.append(S); size += 2 * r - 1
    F = np.array(fam); g = np.ones(1 << nn, dtype=np.int64); g[0] = g[full] = 0
    check(okb and J(g) == -1, f'n = {n}, {nn} sites, qudits of dimension {p}: J is 0 on Bell pairs, 2 on partners, >= 0 on stars, -1 on GHZ; the family F has {len(F)} tables')
    X = U[1:-1:2]; PB = [star(nn, {a: 1, b: 1}) for a, b in partners]; SC = 1 << 24; low = Fraction(0); ok = True
    for x, y in itertools.combinations(range(nn), 2):
        R = X[((X >> x) ^ (X >> y)) & 1 == 0]; M = F[:, R]; d = len(R); pc = [0 if x in q or y in q else 1 for q in partners]      # twice the coefficient of the partner pair
        rhs2 = 2 * g[R] - sum(q * b[R] for q, b in zip(pc, PB))
        A0 = np.rint(np.linalg.lstsq(M.T.astype(float), rhs2 / 2, rcond=None)[0] * SC).astype(np.int64); res = (SC // 2) * rhs2 - A0 @ M
        use = [i for i in range(s) if pc[i]]; Mx = np.vstack([M] + [PB[i][R][None] for i in use]); perm = np.concatenate([np.random.default_rng(100 * x + y).permutation(len(M)), len(M) + np.arange(len(use))]).astype(int)
        rr, rank = flint.nmod_mat(d, len(perm), [int(v) for v in Mx[perm].T.reshape(-1)], Q61).rref(); assert rank == d
        sel = []; i = 0
        for r in range(d):
            while int(rr[r, i]) == 0: i += 1
            sel.append(int(perm[i])); i += 1
        z = flint.fmpz_mat(d, d, [int(v) for v in Mx[sel].T.reshape(-1)]).solve(flint.fmpz_mat(d, 1, [int(v) for v in res])); a = [Fraction(int(v), SC) for v in A0]
        for j, q in enumerate(sel):
            if q < len(M): a[q] += Fraction(int(z[j, 0].p), int(z[j, 0].q)) / SC
            else: ok &= z[j, 0] == 0
        den = math.lcm(*[q.denominator for q in a]); num = np.array([int(q * den) for q in a], dtype=object)
        ok &= all(2 * u == int(v) * den for u, v in zip((num[None, :] @ M.astype(object))[0], rhs2)); low = min(low, min(a))
    check(ok and low > -1, f'n = {n}: all {nn*(nn-1)//2} united pairs: exact decomposition on {d} regions, least coefficient {float(low):.3f} > -1; so GHZ + F is an RT table after every grouping')
    S = g + F.sum(0); W = int(sum(S[1 << (nl + i)] for i in range(s))); pop = np.array([bin(i).count('1') for i in range(1 << nl)])
    def boundary(S0):
        SL = S0 + W * bell; glue = int(max(SL[1 << v] for v in range(nn))); return SL, np.array([int((SL + glue * pop[(U & lm) ^ Y]).min()) for Y in range(1 << nl)])
    SL, H = boundary(S); l, r = sum(int(H[x]) for c, x in law if c > 0), sum(int(H[x]) for c, x in law if c < 0)
    check(T(H) == -1, f'n = {n}: boundary, minimum over all {1 << nn} sets of sites: sides {l} < {r}; {nn + size} qudits, and W = {W}')
    check(T(boundary(S - g)[1]) >= 0, f'control: n = {n} without the GHZ state: no violation')
    if s == 2:      # label z joined to the label a1 by an edge of weight 1
        H2 = [int(H[Y & lm]) + (((Y >> nl) ^ Y) & 1) for Y in range(1 << (nl + 1))]
        check(sum(c * H2[x | (x & 1) << nl] for c, x in law) == -1 and H2[1 << nl] == 1, f'n = {n}: with the last label joined to a1 by an edge of weight 1 the inequality for {n} parties with the group (a1, last label) has the value -1')
    if n == 5:
        m = np.array(np.meshgrid(*[np.arange(6)] * 7, indexing='ij')).reshape(7, -1); pre = [sum((m[v] == q).astype(np.int64) << v for v in range(7)) for q in range(6)]
        lo = {}; ctl = {}
        for name, q in json.load(open('inequalities.json'))['facets'].items():
            idx = [(c, sum(pre['ABCDE'.index(t)] for t in reg)) for reg, c in q.items()]
            lo[name] = int(sum(c * SL[i] for c, i in idx).min()); ctl[name] = int(sum(c * g[i] for c, i in idx).min())
        check(len(lo) == 8 and min(lo.values()) >= 0, f'n = 5: least values of the eight classes of five-party facets over all {6**7} maps: {lo}')
        check(all(v < 0 for q, v in ctl.items() if q != 'SA1'), f'control: GHZ alone violates all classes but subadditivity: {ctl}')
for n in [int(x) for x in sys.argv[1:]] or [5, 6, 7, 8]: run(n)
print('RESULT ALL CHECKS PASSED' if not bad else f'RESULT {bad} CHECKS FAILED'); sys.exit(1 if bad else 0)
