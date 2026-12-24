"""Theorem 9: tests of every part of the proof by hand. Lemma 12, the facts on sides used for Proposition 13, Proposition 13 itself as a matrix rank,
step 1 (united sites) as a statement on spans, step 4 (boundary) for all n = 5, .., 13 with a five-party inequality and for n = 7, .., 10 with a seven-party one.
Exact integers. Ranks are taken modulo a prime: a lower bound for the rank over the rationals, which is what Proposition 13 needs.
usage: python3 check_five_or_more.py      needs numpy; about one minute"""
import sys, itertools
import numpy as np
P = 1000003
bad = 0
def check(ok, text):
    global bad
    if not ok: bad += 1
    print(('ok      ' if ok else 'FAILED  ') + text, flush=True)
has = lambda x, y: x & y == y

class Law:
    """Theta with free sites. Sites: a1,a2,a3 = 0,1,2; e_c = 3+c; free sites 3+l, 4+l, .. with the given triples (i, j, c) = {a_i, a_j, e_c}"""
    def __init__(s, l, triples=()):
        s.l, s.t = l, list(triples); s.f = len(s.t); s.nn = 3 + l + s.f; s.full = (1 << s.nn) - 1; s.nl = 3 + l
        s.legs = [1 << i | 1 << j | 1 << (3 + c % l) for i, j, c in s.t]
        s.part = [(3 + l + m, 3 - i - j) for m, (i, j, c) in enumerate(s.t)]
        s.M = [sum(1 << (3 + (m + d) % l) for d in range(1, l - 1, 2)) for m in range(l)]; s.E = sum(1 << (3 + c) for c in range(l))
        s.theta = [(1 if bin(a).count('1') == 2 else -1, s.M[m] | a) for m in range(l) for a in range(1, 7)] + [(-1, 7)]
        s.J = [(c, s.hat(x)) for c, x in s.theta]; s.sides = [x for c, x in s.J] + [s.full ^ x for c, x in s.J]
    def joins(s, m, x): return bin(x & s.legs[m]).count('1') >= 2
    def hat(s, x): return x | sum(1 << (s.nl + m) for m in range(s.f) if s.joins(m, x))
    def bell(s, x, y): return sum(c for c, r in s.J if (r >> x ^ r >> y) & 1)

def facts(l):
    L = Law(l); K = L.M + [L.E ^ m for m in L.M]; ok = True; e = lambda c: 1 << (3 + c % l); k = l // 2
    for m in range(l):
        N = L.E ^ L.M[m]; ok &= sum(bool(x & e(m)) for x in L.M) == k and L.M[m] | L.M[(m + 1) % l] == L.E ^ e(m)
        ok &= all(any(x & e(m) and not x & e(d) for x in L.M) for d in range(l) if d != m)
        ok &= {x for x in K if has(x, L.M[m])} == {L.M[m], L.M[m] | e(m), L.M[m] | e(m - 1)} and L.M[m] | e(m) == L.E ^ L.M[(m + 1) % l] and L.M[m] | e(m - 1) == L.E ^ L.M[m - 1]
        ok &= [x for x in K if has(x, N)] == [N] and [x for x in K if x & e(m) and x & e(m - 1)] == [N]
        ok &= all(has(N, x) for j, x in enumerate(L.M) if j != m and not x & L.M[m])
    return ok and not any(has(x, 7) and x & L.E or has(x, L.E) and x & 7 for x in L.sides)
def triples(l): return [(i, j, c) for i, j in ((0, 1), (0, 2), (1, 2)) for c in range(l)]
def lemma12(L):
    pp = {frozenset(q) for q in L.part}
    return len({min(x, L.full ^ x) for c, x in L.J}) == 6 * L.l + 1 and all(L.bell(x, y) == (2 if frozenset((x, y)) in pp else 0) for x in range(L.nn) for y in range(x))
def prop13b(l):
    L = Law(l, [(0, 1, 0)]); b = 1 << L.nl; e0 = 8
    return all(bin(x & L.legs[0]).count('1') <= 1 for x in L.sides if not x & b) and all(x == 7 | b or x & e0 and x & 3 in (1, 2) for x in L.sides if has(x, 4 | b)) and not any(has(x, L.E | 4) for x in L.sides)
def step1(l):
    """separation inside L + b_i; for two free sites a side of Theta that one joins and the other does not"""
    ok = True
    for t in triples(l):
        L = Law(l, [t]); six = {1 << L.nl, 1 << L.part[0][1], 1 << L.nl | 1 << L.part[0][1]}; six |= {L.full ^ x for x in six}
        ok &= all(any((r >> x ^ r >> y) & 1 for c, r in L.J if r not in six) for x in range(L.nn) for y in range(x))
    T = Law(l); sd = [x for x in T.sides if x & 7 and x & T.E and not has(x, 7)]
    for t in itertools.permutations(triples(l), 2):
        L = Law(l, t); ok &= any(L.joins(0, x) and not L.joins(1, x) for x in sd)
    return ok

def mul(A, B):
    f = lambda X: np.rint(X.astype(np.float64) @ B.astype(np.float64)).astype(np.int64) % P          # exact: 2^10 * 2^20 * 2^13 < 2^53
    return (f(A & 1023) + (f(A >> 10) << 10)) % P
class Rank:
    def __init__(s, d): s.B = np.zeros((0, d), dtype=np.int64); s.p = []
    def add(s, M):
        M = M % P
        if s.p: M = (M - mul(M[:, s.p], s.B)) % P
        new = []; piv = []
        for i in range(len(M)):
            nz = np.nonzero(M[i])[0]
            if not len(nz): continue
            q = int(nz[0]); M[i] = M[i] * pow(int(M[i, q]), P - 2, P) % P
            col = M[:, q].copy(); col[i] = 0; r = np.nonzero(col)[0]; M[r] = (M[r] - col[r][:, None] * M[i][None]) % P
            new.append(i); piv.append(q)
        if new:
            if s.p: s.B = (s.B - mul(s.B[:, piv], M[new])) % P
            s.B = np.vstack([s.B, M[new]]); s.p += piv
        return len(s.p)


def family(L):
    """null stars and Bell pairs (Y, c) of J on all sites of L; are all stars St(Y;c) >= 0?"""
    nn, full = L.nn, L.full; T = np.arange(1 << nn, dtype=np.int64); fam = []; pos = True
    bl = [[L.bell(x, y) if x != y else 0 for y in range(nn)] for x in range(nn)]
    for c in range(nn):
        v = np.zeros(1 << nn, dtype=np.int64)
        for co, x in L.J: v += co * ((T & ~(x if not x >> c & 1 else full ^ x)) == 0)
        tot = sum((T >> x & 1) * bl[x][c] for x in range(nn)); one = (T & (T - 1)) == 0
        val = np.where(one, tot, tot - v); ok = (T > 0) & (T >> c & 1 == 0); pos &= bool((val[ok] >= 0).all())
        fam += [(int(t), c) for t in T[ok & (val == 0)] if t & (t - 1) or t < 1 << c]
    return pos, fam
def rows(fam, X, full):
    M = np.zeros((len(fam), len(X)), dtype=np.int64)
    for i, (t, c) in enumerate(fam):
        Y = np.where(X >> c & 1 == 1, full ^ X, X) & t; M[i] = Y == t
        if t & (t - 1): M[i] = sum((Y >> x) & 1 for x in range(int(full).bit_length()) if t >> x & 1) - M[i]
    return M
def span(M, stop=None):
    R = Rank(M.shape[1]); r = 0
    for a in range(0, len(M), 256):
        r = R.add(M[a:a + 256])
        if stop and r >= stop: break
    return R, r
def prop13(l, t):
    """codimension of the span of the null tables, and do J and the mutual information of b and its partner vanish on them"""
    L = Law(l, t); pos, fam = family(L); X = np.arange(1, 1 << (L.nn - 1), dtype=np.int64) << 1; d = len(X)
    form = lambda Q: np.bincount([((x if not x & 1 else L.full ^ x) >> 1) - 1 for c, x in Q], weights=[c for c, x in Q], minlength=d).astype(np.int64)
    K = np.array([form(L.J)] + [form([(1, 1 << z), (1, 1 << q), (-1, 1 << z | 1 << q)]) for z, q in L.part])
    M = rows([fam[i] for i in np.random.default_rng(2).permutation(len(fam))], X, L.full); van = not (M @ K.T).any()
    return pos and van, d, d - span(M, d - len(K))[1], len(fam)
def united(l, ts, only=None, control=False):
    """step 1: for each pair of sites of V the united GHZ table (GHZ on L, free sites isolated) is in the span of the united null tables"""
    f = len(ts); nn = 3 + l + f; full = (1 << nn) - 1; X = np.arange(1, 1 << (nn - 1), dtype=np.int64) << 1; Lm = (1 << (3 + l)) - 1; M = []
    for m, t in enumerate(ts):
        if control and m: break
        L = Law(l, [t]); fam = family(L)[1]; Z = (X & Lm) | (X >> (3 + l + m) & 1) << (3 + l); M.append(rows(fam, Z, L.full))
    M = np.vstack(M); g = (((X & Lm) != 0) & ((X & Lm) != Lm)).astype(np.int64); ok = True
    for u, v in only or itertools.combinations(range(nn), 2):
        c = ((X >> u ^ X >> v) & 1) == 0; R, r = span(M[:, c]); ok &= R.add(g[c][None].copy()) == r
    return ok
def boundary(l, ts, seed=5):
    """step 4 with random multiplicities 1..4 of the null tables and random further edges: Theta(H), H by the minimum over all sets of free sites"""
    f = len(ts); nl = 3 + l; rng = np.random.default_rng(seed); A = Law(l, ts); X = np.arange(1 << nl, dtype=np.int64); best = None; Lm = (1 << nl) - 1
    fam = []
    for m, t in enumerate(ts):
        q = family(Law(l, [t]))[1]; q = [q[i] for i in rng.choice(len(q), min(len(q), 60), replace=False)]; fam += [(m, y, c, int(rng.integers(1, 5))) for y, c in q]
    ghz = lambda X: ((X != 0) & (X != Lm)).astype(np.int64)
    part = lambda X, m, z: sum(k * rows([(y, c)], X | z << nl, (1 << (nl + 1)) - 1)[0] for q, y, c, k in fam if q == m)      # tables on L and b_m, b_m in the region iff z = 1
    V = [[part(X, m, z) for z in (0, 1)] for m in range(f)]
    lam = sum(int(V[m][1][0]) for m in range(f)); pc = lambda z: sum(z >> i & 1 for i in range(nl))
    for C in range(1 << f):
        cut = sum(3 - pc(X & A.legs[m]) if C >> m & 1 else pc(X & A.legs[m]) for m in range(f)); w = ghz(X) + sum(V[m][C >> m & 1] for m in range(f)) + lam * cut
        best = w if best is None else np.minimum(best, w)
    return sum(c * int(best[x]) for c, x in A.theta)

odd = range(3, 16, 2)
check(all(facts(l) for l in odd), 'facts (i), (ii) on the matchings of an odd cycle, and the sides of Theta; length 3 to 15')
check(all(lemma12(Law(l)) and all(lemma12(Law(l, [t])) for t in triples(l)) for l in range(3, 12, 2)), 'Lemma 12 for all triples and all pairs of sites, length 3 to 11')
check(all(prop13b(l) for l in odd), 'the statements on sides in the proof of Proposition 13(b), length 3 to 15')
check(all(step1(l) for l in range(3, 12, 2)), 'step 1: separation of pairs, and a side that one free site joins and the other does not, all triples, length 3 to 11')
for l in (3, 5, 7):
    for t in ([], [(0, 1, 0)]):
        ok, d, cod, m = prop13(l, t); check(ok and cod == 1 + len(t), f'Proposition 13({"b" if t else "a"}), length {l}: J >= 0 on all stars, {m} null tables, codimension {cod} in dimension {d}')
T3, T5 = triples(3), triples(5)
check(all(united(3, [T3[0], t], [(6, 7)]) for t in T3[1:]) and all(united(5, [T5[0], t], [(8, 9)]) for t in (T5[1], T5[2], T5[5], T5[7])), 'step 1 as a span: two free sites united, for the 8 choices of the second triple (length 3) and 4 choices (length 5)')
check(united(3, T3[:1]) and united(3, T3[:2]) and united(3, T3[1:4]) and united(5, T5[:1]), 'step 1 as a span: all pairs of sites, n = 5, 6, 7 (length 3 with 1, 2, 3 free sites) and n = 7 (length 5)')
val = {3 + 1 + f: boundary(3, T3[:f]) for f in range(1, 10)}; check(set(val.values()) == {-1}, f'step 4, length 3: Theta(H) for n = 5, .., 13: {val}')
val = {5 + 1 + f: boundary(5, T5[3:3 + f]) for f in range(1, 5)}; check(set(val.values()) == {-1}, f'step 4, length 5: Theta(H) for n = 7, .., 10: {val}')
check(not united(3, T3[:2], [(6, 7)], control=True), 'control: with the null tables of one free site alone the united GHZ table is not in the span')
L = Law(5, [(0, 1, 0)]); L.part = [(8, 1)]; check(not lemma12(L), 'control: Lemma 12 with a2 in place of a3 as the partner is rejected')
L = Law(5, [(0, 1, 0)]); L.J = [(c, x & ~(1 << 8)) for c, x in L.J]; check(not lemma12(L), 'control: J with the free site left out of all regions is rejected')
print('RESULT ALL CHECKS PASSED' if not bad else f'RESULT {bad} CHECKS FAILED'); sys.exit(1 if bad else 0)
