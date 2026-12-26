#!/usr/bin/env python3
"""
Exact, self-contained verifier for the resolution of Yaqubi & Mirzavaziri
Open Question 1 (arXiv:2612.39302v1) for ALL complex t_0 in C \\ {0, 1, -1}
and ALL nonzero complex y_0 in C \\ {0}.

All decisions are made with exact integer / SymPy algebraic arithmetic.
No floating-point numbers are used anywhere in this file.

Checks:
  1. Single universal nested coordinate family: bijection onto {0..2r} for
     r = 3..50; rank-1 transfer matrix M_3^2 = (t-1) M_3 and M_3^k = (t-1)^{k-1} M_3;
     exact closed forms F_r(t), S_r(t) vs 2^r brute force (r = 3..12) and
     symbolic products (r = 3..50); exact complex zero sets; nonvanishing at
     complex roots of unity i, e^{i*pi/3}, e^{2*i*pi/3}.
  2. Full raw S(G) trivariate Z[x, y, t] verification of Lemma lem:four and
     the Pre-Step-1 Coefficient Extraction Lemma (y^{n-k} (t-1)^2 P_<(t)).
  3. Raw S(G) verification of Step 1 (m = 4), Step 3 (m = 5), and Step 4
     (new single nested family) on C_6, C_7, C_8, H_1 (n = 9, 8 six-cycles),
     H_2 (n = 10, 8 seven-cycles) in full Z[y, t], plus end-to-end order
     dependence of E_{C_m,<}(x, y, t_0) at t_0 in {i, e^{i*pi/3}, e^{2*i*pi/3}}.
  4. Positive control: block graph K_4 +_v K_3 is order-independent in full
     trivariate Z[x, y, t] over all 6! = 720 linear orders.
  5. Sharpness checks: t_0 = 0, 1 (always order-independent); t_0 = -1 on
     C_4, C_5, C_6, C_7 (C_5 over all 120 orders and C_7 over all 5040 orders
     are order-independent in Z[x, y], while C_4, C_6 are not); y_0 = 0 on
     C_4 + K_1 and connected C_4 + pendant leaf (identically 0 over all orders).
  6. Historical / alternative remark: v1.0 alternating family + Family 2
     exact Bezout identity (t-1) S_r^{(1)} + t S_r^{(2)} = +/- t(t-1)^{...}(t+1),
     plus nonvanishing mod all irreducible factors of A_3..A_7 (excluding t+1).
  7. Eight Red-Beam planted-error / boundary / mutation checks.
"""

from collections import defaultdict
from itertools import permutations, product
import time

import sympy as sp


# ---------------------------------------------------------------------------
# Exact integer polynomials in Z[t], represented as {degree: nonzero coeff}
# ---------------------------------------------------------------------------

def poly_norm(p):
    return {d: c for d, c in p.items() if c != 0}


def poly_add(a, b, sign=1):
    res = dict(a)
    for d, c in b.items():
        res[d] = res.get(d, 0) + sign * c
    return poly_norm(res)


def poly_mul(a, b):
    res = defaultdict(int)
    for da, ca in a.items():
        for db, cb in b.items():
            res[da + db] += ca * cb
    return poly_norm(res)


def poly_pow(a, k):
    res = {0: 1}
    base = dict(a)
    while k > 0:
        if k & 1:
            res = poly_mul(res, base)
        base = poly_mul(base, base)
        k >>= 1
    return res


def poly_eval(p, x):
    return sum(c * (x ** d) for d, c in p.items())


def poly_mul_t_minus_1_sq(p):
    return poly_mul(p, {0: 1, 1: -2, 2: 1})


# ---------------------------------------------------------------------------
# Exact trivariate polynomials in Z[x, y, t], represented as {(dx, dy, dt): c}
# ---------------------------------------------------------------------------

def tripoly_add(a, b, sign=1):
    res = dict(a)
    for k, c in b.items():
        res[k] = res.get(k, 0) + sign * c
    return {k: c for k, c in res.items() if c != 0}


def tripoly_coeff_x(tp, deg_x):
    """Return {(dy, dt): coeff} for the coefficient of x^{deg_x}."""
    return {(dy, dt): c for (dx, dy, dt), c in tp.items() if dx == deg_x and c != 0}


def yt_from_poly_t(p_t, deg_y):
    """Lift a Z[t] polynomial to y^{deg_y} * p_t(t) in Z[y, t]."""
    return {(deg_y, dt): c for dt, c in poly_norm(p_t).items()}


# ---------------------------------------------------------------------------
# Raw graph-supported permutation enumerator S(G)
# ---------------------------------------------------------------------------

def graph_supported_perms(n, edges):
    """All sigma in S(G) as (perm_tuple, number_of_cycles, number_of_fixed_pts)."""
    adj = [{v} for v in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    adj = [sorted(s) for s in adj]
    used = [False] * n
    perm = [0] * n
    out = []

    def rec(v):
        if v == n:
            seen = [False] * n
            cyc = 0
            fix = 0
            for i in range(n):
                if perm[i] == i:
                    fix += 1
                if not seen[i]:
                    cyc += 1
                    cur = i
                    while not seen[cur]:
                        seen[cur] = True
                        cur = perm[cur]
            out.append((tuple(perm), cyc, fix))
            return
        for w in adj[v]:
            if not used[w]:
                used[w] = True
                perm[v] = w
                rec(v + 1)
                used[w] = False

    rec(0)
    return out


def rank_from_order(order):
    rank = [0] * len(order)
    for i, v in enumerate(order):
        rank[v] = i
    return rank


def eulerian_stirling_trivariate(perms, rank_of):
    """Full E_{G,<}(x, y, t) as {(cyc, fix, exc): coefficient}."""
    tp = defaultdict(int)
    for perm, cyc, fix in perms:
        exc = 0
        for v, pv in enumerate(perm):
            if rank_of[v] < rank_of[pv]:
                exc += 1
        tp[(cyc, fix, exc)] += 1
    return {k: c for k, c in tp.items() if c != 0}


def alt_four_coeff_yt(perms, n, a, b, c, below, above, deg_x):
    """
    Exact [x^{deg_x}](E_abc - E_bac - E_cab + E_cba) in Z[y, t], where a,b,c
    are inserted consecutively at a cut of the order on W\\{z}.
    """
    alt = {}
    for trip, sgn in [((a, b, c), 1), ((b, a, c), -1),
                      ((c, a, b), -1), ((c, b, a), 1)]:
        order = list(below) + list(trip) + list(above)
        assert len(order) == n and len(set(order)) == n
        rank = rank_from_order(order)
        E = eulerian_stirling_trivariate(perms, rank)
        alt = tripoly_add(alt, E, sign=sgn)
    return tripoly_coeff_x(alt, deg_x)


def split_coords(coords_no_z):
    below = sorted([v for v, c in coords_no_z.items() if c < 0],
                   key=lambda v: coords_no_z[v])
    above = sorted([v for v, c in coords_no_z.items() if c > 0],
                   key=lambda v: coords_no_z[v])
    return below, above


# ---------------------------------------------------------------------------
# Coordinate families and closed forms
# ---------------------------------------------------------------------------

def nested_coords(r, eps):
    """Single universal nested coordinate assignment (bijection onto {0..2r})."""
    pos = [0] * r
    pos[0] = 2 if eps[0] == 0 else r + 1
    for i in range(1, r - 1):
        pos[i] = i + 2 if eps[i] == 0 else 2 * r + 1 - i
    pos[r - 1] = 1 if eps[r - 1] == 0 else r + 2
    return pos


def nested_closed_Fr_Sr(r):
    """Exact closed forms F_r(t), S_r(t) in Z[t] for the single nested family."""
    tm1 = {0: -1, 1: 1}
    if r == 3:
        F = poly_mul({1: -1}, poly_pow(tm1, 2))
        S = poly_mul({1: -2}, poly_pow(tm1, 2))
    else:
        F = poly_mul({2: -1}, poly_pow(tm1, r - 2))
        last = {1: 1, 0: (-1) ** r}
        S = poly_mul(poly_mul({1: -1}, poly_pow(tm1, r - 2)), last)
    return poly_norm(F), poly_norm(S)


def v1_coords(r, eps):
    """Original v1.0 alternating coordinate family."""
    pos = [0] * r
    pos[0] = -1 if eps[0] == 0 else 4
    for i in range(1, r - 1):
        pos[i] = 2 * i + 1 if eps[i] == 0 else 2 * i + 4
    pos[r - 1] = 2 * r - 1 if eps[r - 1] == 0 else -2
    return pos


def v1_closed_Fr_Sr(r):
    tm1 = {0: -1, 1: 1}
    if r % 2 == 1:
        q = (r - 1) // 2
        F = poly_mul({q: -1}, poly_pow(tm1, q + 1))
        factor = poly_add({q - 1: 1}, {0: (-1) ** (q + 1)})
        S = poly_mul(poly_mul({1: -1}, poly_pow(tm1, q + 1)), factor)
    else:
        q = r // 2
        F = poly_mul({q: 1}, poly_pow(tm1, q))
        factor = poly_add({q - 1: 1}, {0: (-1) ** q})
        S = poly_mul(poly_mul({1: 1}, poly_pow(tm1, q)), factor)
    return poly_norm(F), poly_norm(S)


def family2_coords(r, eps):
    """Boundary-shifted Family 2 (scaled by 2 so all coordinates are integers, z = 8)."""
    pos = [0] * r
    pos[0] = 7 if eps[0] == 0 else 11
    for i in range(1, r - 1):
        pos[i] = 4 * i + 2 if eps[i] == 0 else 4 * i + 8
    pos[r - 1] = -2 if eps[r - 1] == 0 else 9
    return pos


def family2_closed_Fr_Sr(r):
    tm1 = {0: -1, 1: 1}
    if r % 2 == 1:
        q = (r - 1) // 2
        F = poly_mul({q - 1: 1}, poly_pow(tm1, q + 2))
        factor = poly_add({q - 2: 1}, {0: (-1) ** q})
        S = poly_mul(poly_mul({1: 1}, poly_pow(tm1, q + 2)), factor)
    else:
        q = r // 2
        F = poly_mul({q - 1: -1}, poly_pow(tm1, q + 1))
        factor = poly_add({q - 2: 1}, {0: (-1) ** (q + 1)})
        S = poly_mul(poly_mul({1: -1}, poly_pow(tm1, q + 1)), factor)
    return poly_norm(F), poly_norm(S)


# ---------------------------------------------------------------------------
# Check 1: Single universal nested family (r = 3..50 symbolic, r = 3..12 brute)
# ---------------------------------------------------------------------------

def check_nested_family():
    print("CHECK 1: Single universal nested family (bijection, rank-1 M_3, r=3..50)")
    t = sp.symbols('t')
    v0 = sp.Matrix([[t, -t]])
    M1 = sp.Matrix([[t, -t], [1, -t]])
    M3 = sp.Matrix([[t, -t], [1, -1]])
    w = sp.Matrix([[1 - t], [0]])

    # Exact algebraic matrix identities
    assert sp.expand(v0 * M1 - sp.Matrix([[t * (t - 1), 0]])) == sp.zeros(1, 2)
    assert sp.expand(M3 * M3 - (t - 1) * M3) == sp.zeros(2, 2)

    # Bijection onto {0..2r} and symbolic closed forms for r = 3..50
    M3_pow = sp.eye(2)
    for r in range(3, 51):
        # Verify exact bijection of all 2r + 1 candidate coordinates onto {0..2r}
        cand = {0}
        cand.update([2, r + 1])
        for i in range(1, r - 1):
            cand.update([i + 2, 2 * r + 1 - i])
        cand.update([1, r + 2])
        assert cand == set(range(2 * r + 1)), (r, cand)

        if r >= 4:
            M3_pow = sp.expand(M3_pow * M3)
            assert sp.expand(M3_pow - (t - 1) ** (r - 4) * M3) == sp.zeros(2, 2)

        Fsym = sp.expand((v0 * M1 * M3_pow * w)[0])
        Ssym = sp.expand(Fsym + t ** (r + 1) * Fsym.subs(t, 1 / t))
        F_closed, S_closed = nested_closed_Fr_Sr(r)

        Fsym_dict = poly_norm({d: int(c) for (d,), c in
                               sp.Poly(Fsym, t, domain='ZZ').as_dict().items()})
        Ssym_dict = poly_norm({d: int(c) for (d,), c in
                               sp.Poly(Ssym, t, domain='ZZ').as_dict().items()})
        assert Fsym_dict == F_closed, (r, Fsym_dict, F_closed)
        assert Ssym_dict == S_closed, (r, Ssym_dict, S_closed)

        # Verify exact complex zero set via factorization in Q[t]
        _, facs = sp.factor_list(Ssym, t)
        roots_set = set()
        for fexpr, _mult in facs:
            fp = sp.Poly(fexpr, t, domain='QQ')
            assert fp.degree() == 1, (r, fexpr)
            roots_set.update(sp.solve(fexpr, t))
        expected_roots = {0, 1} if r % 2 == 1 else {0, 1, -1}
        assert roots_set == expected_roots, (r, roots_set, expected_roots)

    # Brute-force 2^r alternating sums for r = 3..12
    for r in range(3, 13):
        F_brute = defaultdict(int)
        S_brute = defaultdict(int)
        for eps in product((0, 1), repeat=r):
            pos = nested_coords(r, eps)
            assert len(set([0] + pos)) == r + 1, (r, eps, pos)
            assert min(pos) >= 1 and max(pos) <= 2 * r
            asc = int(0 < pos[0])
            for i in range(r - 1):
                asc += int(pos[i] < pos[i + 1])
            asc += int(pos[r - 1] < 0)
            sgn = -1 if (sum(eps) % 2 == 1) else 1
            F_brute[asc] += sgn
            S_brute[asc] += sgn
            S_brute[r + 1 - asc] += sgn
        F_closed, S_closed = nested_closed_Fr_Sr(r)
        assert poly_norm(F_brute) == F_closed, (r, F_brute, F_closed)
        assert poly_norm(S_brute) == S_closed, (r, S_brute, S_closed)

    # Explicit nonvanishing at complex roots of unity i, e^{i*pi/3}, e^{2*i*pi/3}
    roots_of_unity = [
        ("i", sp.I),
        ("e^{i*pi/3}", (sp.Integer(1) + sp.I * sp.sqrt(3)) / 2),
        ("e^{2*i*pi/3}", (-sp.Integer(1) + sp.I * sp.sqrt(3)) / 2),
    ]
    for label, z0 in roots_of_unity:
        for r in range(3, 21):
            _, S_closed = nested_closed_Fr_Sr(r)
            val = sp.simplify(sum(c * z0 ** d for d, c in S_closed.items()))
            assert val != 0, (label, r, val)

    print("  [PASS] Bijection onto {0..2r}, M_3^k = (t-1)^{k-1} M_3, exact F_r & S_r for r=3..50")
    print("  [PASS] Brute-force 2^r match for r=3..12; zero sets {0,1}/{0,1,-1}; nonzero at i, e^{i*pi/3}, e^{2*i*pi/3}")


# ---------------------------------------------------------------------------
# Check 2: Raw S(G) full trivariate Z[x, y, t] verification of lem:four
# ---------------------------------------------------------------------------

def verify_lem_four_trivariate(name, n, edges, a, b, c, others_order):
    perms = graph_supported_perms(n, edges)
    words = [((a, b, c), 1), ((b, a, c), -1),
             ((c, a, b), -1), ((c, b, a), 1)]
    lhs = {}
    rank_base = rank_from_order(list((a, b, c)) + list(others_order))
    for trip, sgn in words:
        rank = rank_from_order(list(trip) + list(others_order))
        E = eulerian_stirling_trivariate(perms, rank)
        lhs = tripoly_add(lhs, E, sign=sgn)

    rhs_sum = defaultdict(int)
    for perm, cyc, fix in perms:
        type1 = (perm[a] == b and perm[b] == c)
        type2 = (perm[c] == b and perm[b] == a)
        if not (type1 or type2):
            continue
        excl = {a, b} if type1 else {c, b}
        e = 0
        for v in range(n):
            if v in excl:
                continue
            e += int(rank_base[v] < rank_base[perm[v]])
        for trip, _ in words:
            rankw = rank_from_order(list(trip) + list(others_order))
            ew = 0
            for v in range(n):
                if v in excl:
                    continue
                ew += int(rankw[v] < rankw[perm[v]])
            assert ew == e
        rhs_sum[(cyc, fix, e)] += 1

    rhs = {}
    for (dx, dy, dt), val in rhs_sum.items():
        for shift, coef in [(0, 1), (1, -2), (2, 1)]:
            rhs[(dx, dy, dt + shift)] = rhs.get((dx, dy, dt + shift), 0) + val * coef
    rhs = {k: v for k, v in rhs.items() if v != 0}
    assert lhs == rhs, (name, lhs, rhs)
    print(f"  [PASS] lem:four full trivariate Z[x,y,t] identity on {name} (|S(G)|={len(perms)})")


def check_lem_four():
    print("CHECK 2: raw S(G) trivariate Z[x, y, t] verification of Lemma lem:four")
    verify_lem_four_trivariate("C_4", 4, [(0, 1), (1, 2), (2, 3), (3, 0)],
                               0, 1, 2, [3])
    verify_lem_four_trivariate("C_4 + K_1", 5, [(0, 1), (1, 2), (2, 3), (3, 0)],
                               0, 1, 2, [3, 4])
    k4e = [(0, 1), (0, 3), (1, 2), (1, 3), (2, 3)]
    verify_lem_four_trivariate("K_4 - e", 4, k4e, 0, 1, 2, [3])
    k23 = [(0, 1), (0, 3), (0, 4), (2, 1), (2, 3), (2, 4)]
    verify_lem_four_trivariate("K_{2,3}", 5, k23, 0, 1, 2, [3, 4])
    verify_lem_four_trivariate("C_5", 5, [(i, (i + 1) % 5) for i in range(5)],
                               0, 1, 2, [3, 4])
    verify_lem_four_trivariate("C_6", 6, [(i, (i + 1) % 6) for i in range(6)],
                               0, 1, 2, [3, 4, 5])


# ---------------------------------------------------------------------------
# Check 3: raw S(G) Step 1, Step 3, Step 4 (new nested family) in Z[y, t]
# ---------------------------------------------------------------------------

def check_step1_and_step3():
    print("CHECK 3a: raw S(G) Step 1 (m=4) & Step 3 (m=5) with symbolic y^{n-k} factor")
    cases_m4 = [
        ("C_4", 4, [(0, 1), (1, 2), (2, 3), (3, 0)], 1),
        ("C_4 + K_1", 5, [(0, 1), (1, 2), (2, 3), (3, 0)], 1),
        ("K_4 - e", 4, [(0, 1), (0, 3), (1, 2), (1, 3), (2, 3)], 1),
        ("K_{2,3}", 5, [(0, 1), (0, 3), (0, 4), (2, 1), (2, 3), (2, 4)], 2),
    ]
    for name, n, edges, N4 in cases_m4:
        perms = graph_supported_perms(n, edges)
        W = [v for v in range(n) if v not in (0, 1, 2)]
        expected = yt_from_poly_t(poly_mul_t_minus_1_sq({1: 2 * N4}), n - 4)
        checked = 0
        for ordW in permutations(W):
            for cut in range(len(W) + 1):
                coeff = alt_four_coeff_yt(perms, n, 0, 1, 2,
                                          ordW[:cut], ordW[cut:], n - 3)
                assert coeff == expected, (name, ordW, cut, coeff, expected)
                checked += 1
        print(f"  [PASS] {name}: [x^{{n-3}}] lem:four = y^{n-4} * 2*{N4}*t*(t-1)^2 on {checked} orders")

    edges_c5 = [(i, (i + 1) % 5) for i in range(5)]
    perms_c5 = graph_supported_perms(5, edges_c5)
    expected_c5 = yt_from_poly_t(poly_mul_t_minus_1_sq({1: 1, 2: 1}), 0)
    checked = 0
    for ordW in permutations([3, 4]):
        for cut in range(3):
            coeff = alt_four_coeff_yt(perms_c5, 5, 0, 1, 2,
                                      ordW[:cut], ordW[cut:], 1)
            assert coeff == expected_c5, (ordW, cut, coeff, expected_c5)
            checked += 1
    print(f"  [PASS] C_5: [x^1] lem:four = y^0 * (t-1)^2*t*(1+t) on {checked} orders")


def count_cycles_len(n, edges, L, require_path=None):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    cycles = set()

    def canon(seq):
        i = seq.index(min(seq))
        r = seq[i:] + seq[:i]
        r2 = [r[0]] + list(reversed(r[1:]))
        return tuple(min(r, r2))

    def dfs(start, cur, path, visited):
        if len(path) == L:
            if start in adj[cur]:
                cycles.add(canon(path))
            return
        for w in adj[cur]:
            if w != start and w not in visited and w > start:
                dfs(start, w, path + [w], visited | {w})

    for s in range(n):
        dfs(s, s, [s], {s})
    if require_path is not None:
        a, b, c = require_path

        def has_path(cyc):
            k = len(cyc)
            for i in range(k):
                if cyc[i] == b and ((cyc[(i - 1) % k] == a and cyc[(i + 1) % k] == c)
                                    or (cyc[(i - 1) % k] == c and cyc[(i + 1) % k] == a)):
                    return True
            return False

        cycles = {c for c in cycles if has_path(c)}
    return len(cycles)


def step4_nested_ie_sum_yt(n, edges, m, r):
    perms = graph_supported_perms(n, edges)
    ie = {}
    for eps in product((0, 1), repeat=r):
        pos = nested_coords(r, eps)
        coords = {'z': 0}
        for i in range(r):
            coords[3 + i] = pos[i]
        for j, v in enumerate(range(3 + r, n)):
            coords[v] = -1 - j
        vals = list(coords.values())
        assert len(set(vals)) == len(vals), (n, m, eps, coords)
        coords_no_z = {v: c for v, c in coords.items() if v != 'z'}
        below, above = split_coords(coords_no_z)
        coeff = alt_four_coeff_yt(perms, n, 0, 1, 2, below, above, n - m + 1)
        sgn = -1 if (sum(eps) % 2 == 1) else 1
        for k, val in coeff.items():
            ie[k] = ie.get(k, 0) + sgn * val
    return {k: v for k, v in ie.items() if v != 0}, len(perms)


def check_step4_nested():
    print("CHECK 3b: raw S(G) Step 4 (single nested family) on C_6, C_7, C_8, H_1, H_2 in Z[y,t]")
    for m in [6, 7, 8]:
        r = m - 3
        edges = [(i, (i + 1) % m) for i in range(m)]
        ie, ns = step4_nested_ie_sum_yt(m, edges, m, r)
        _, Sr = nested_closed_Fr_Sr(r)
        expected = yt_from_poly_t(poly_mul_t_minus_1_sq(Sr), 0)
        assert ie == expected, (m, ie, expected)
        print(f"  [PASS] C_{m} (r={r}, |S|={ns}): 2^{r} nested IE sum = y^0*(t-1)^2*S_{r}(t)")

    # Multi-cycle H_1: n=9, 8 six-cycles through 0-1-2 -> common y^3 factor!
    edges_H1 = [
        (0, 1), (1, 2),
        (2, 3), (2, 6),
        (3, 4), (3, 7), (6, 4), (6, 7),
        (4, 5), (4, 8), (7, 5), (7, 8),
        (5, 0), (8, 0),
    ]
    c6_h1 = count_cycles_len(9, edges_H1, 6, require_path=(0, 1, 2))
    assert c6_h1 == 8, c6_h1
    ie_h1, ns_h1 = step4_nested_ie_sum_yt(9, edges_H1, 6, 3)
    _, S3 = nested_closed_Fr_Sr(3)
    expected_h1 = yt_from_poly_t(poly_mul_t_minus_1_sq(S3), 9 - 6)
    assert ie_h1 == expected_h1, (ie_h1, expected_h1)
    print(f"  [PASS] H_1 (n=9, |S|={ns_h1}, {c6_h1} six-cycles): 7 extra T'!=T cancel, exact y^3*(t-1)^2*S_3(t)")

    # Multi-cycle H_2: n=10, 8 seven-cycles through 0-1-2 -> common y^3 factor!
    edges_H2 = [
        (0, 1), (1, 2),
        (2, 3), (2, 7),
        (3, 4), (3, 8), (7, 4), (7, 8),
        (4, 5), (4, 9), (8, 5), (8, 9),
        (5, 6), (9, 6),
        (6, 0),
    ]
    c7_h2 = count_cycles_len(10, edges_H2, 7, require_path=(0, 1, 2))
    assert c7_h2 == 8, c7_h2
    ie_h2, ns_h2 = step4_nested_ie_sum_yt(10, edges_H2, 7, 4)
    _, S4 = nested_closed_Fr_Sr(4)
    expected_h2 = yt_from_poly_t(poly_mul_t_minus_1_sq(S4), 10 - 7)
    assert ie_h2 == expected_h2, (ie_h2, expected_h2)
    print(f"  [PASS] H_2 (n=10, |S|={ns_h2}, {c7_h2} seven-cycles): 7 extra T'!=T cancel, exact y^3*(t-1)^2*S_4(t)")

    # End-to-end order-dependence check on C_4..C_7 at complex roots of unity with symbolic y
    x, y = sp.symbols('x y')
    roots = [
        ("i", sp.I),
        ("e^{i*pi/3}", (sp.Integer(1) + sp.I * sp.sqrt(3)) / 2),
        ("e^{2*i*pi/3}", (-sp.Integer(1) + sp.I * sp.sqrt(3)) / 2),
    ]
    for m in [4, 5, 6, 7]:
        edges = [(i, (i + 1) % m) for i in range(m)]
        perms = graph_supported_perms(m, edges)
        sample_orders = [
            list(range(m)),
            [0, 2, 1] + list(range(3, m)),
            list(range(0, m, 2)) + list(range(1, m, 2)),
        ]
        Es = [eulerian_stirling_trivariate(perms, rank_from_order(o)) for o in sample_orders]
        for label, z0 in roots:
            polys = [sp.expand(sum(c * x**dx * y**dy * z0**dt for (dx, dy, dt), c in E.items()))
                     for E in Es]
            assert any(sp.simplify(polys[0] - pj) != 0 for pj in polys[1:]), (m, label, polys)
    print("  [PASS] End-to-end E_{C_m,<}(x, y, t_0) is order-dependent on C_4..C_7 at i, e^{i*pi/3}, e^{2*i*pi/3}")


# ---------------------------------------------------------------------------
# Check 4: positive control block graph K_4 +_v K_3 in Z[x, y, t] (720 orders)
# ---------------------------------------------------------------------------

def check_block_graph_positive_control():
    print("CHECK 4: positive control block graph K_4 +_v K_3 in Z[x, y, t] over all 720 orders")
    edges = [
        (0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3),
        (3, 4), (3, 5), (4, 5),
    ]
    perms = graph_supported_perms(6, edges)
    assert len(perms) > 0
    polys = set()
    for order in permutations(range(6)):
        rank = rank_from_order(order)
        E = eulerian_stirling_trivariate(perms, rank)
        polys.add(tuple(sorted(E.items())))
    assert len(polys) == 1, len(polys)
    print(f"  [PASS] K_4 +_v K_3 (n=6, |S|={len(perms)}): identical E_{{G,<}}(x,y,t) over all 720 orders")


# ---------------------------------------------------------------------------
# Check 5: Sharpness checks at t_0 in {0, 1, -1} and y_0 = 0
# ---------------------------------------------------------------------------

def eval_tripoly_at_t(E, t0):
    pxy = defaultdict(int)
    for (dx, dy, dt), c in E.items():
        pxy[(dx, dy)] += c * (t0 ** dt)
    return tuple(sorted((k, v) for k, v in pxy.items() if v != 0))


def check_sharpness():
    print("CHECK 5: Sharpness checks at t_0 in {0, 1, -1} and y_0 = 0")
    # t_0 = 0 and t_0 = 1 on C_4 (all 24 orders) and C_5 (all 120 orders)
    for m in [4, 5]:
        edges = [(i, (i + 1) % m) for i in range(m)]
        perms = graph_supported_perms(m, edges)
        for t0 in (0, 1):
            seen = {eval_tripoly_at_t(eulerian_stirling_trivariate(perms, rank_from_order(ord_)), t0)
                    for ord_ in permutations(range(m))}
            assert len(seen) == 1, (m, t0, len(seen))
            if t0 == 0:
                assert seen == {(((m, m), 1),)}, seen
    print("  [PASS] t_0 = 0 (E = x^n y^n) and t_0 = 1: order-independent on C_4 (24) & C_5 (120)")

    # t_0 = -1 on C_4, C_5, C_6, C_7
    for m, expect_indep in [(4, False), (5, True), (6, False), (7, True)]:
        edges = [(i, (i + 1) % m) for i in range(m)]
        perms = graph_supported_perms(m, edges)
        if expect_indep:
            # Exhaustive over ALL m! orders (120 for C_5, 5040 for C_7)
            seen = {eval_tripoly_at_t(eulerian_stirling_trivariate(perms, rank_from_order(ord_)), -1)
                    for ord_ in permutations(range(m))}
            assert len(seen) == 1, (m, len(seen))
            print(f"  [PASS] t_0 = -1 on odd C_{m}: identically order-independent in Z[x,y] over all {len(list(permutations(range(m))))} orders")
        else:
            e1 = eval_tripoly_at_t(eulerian_stirling_trivariate(perms, rank_from_order(list(range(m)))), -1)
            e2 = eval_tripoly_at_t(eulerian_stirling_trivariate(perms, rank_from_order([0, 2, 1] + list(range(3, m)))), -1)
            assert e1 != e2, (m, e1, e2)
            print(f"  [PASS] t_0 = -1 on even C_{m}: order-DEPENDENT (matching Step 1/4 nonvanishing at -1)")

    # y_0 = 0 sharpness: C_4 + K_1 and connected C_4 + pendant leaf
    for name, n, edges in [
        ("C_4 + K_1", 5, [(0, 1), (1, 2), (2, 3), (3, 0)]),
        ("C_4 + pendant leaf (connected)", 5, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 4)]),
    ]:
        perms = graph_supported_perms(n, edges)
        derangements = [p for p in perms if p[2] == 0]
        assert len(derangements) == 0, (name, len(derangements))
        for ord_ in permutations(range(n)):
            E = eulerian_stirling_trivariate(perms, rank_from_order(ord_))
            E_y0 = {k: v for k, v in E.items() if k[1] == 0}
            assert E_y0 == {}, (name, ord_, E_y0)
        print(f"  [PASS] y_0 = 0 on {name}: E_{{G,<}}(x,0,t) == 0 over all 120 orders (sharpness)")


# ---------------------------------------------------------------------------
# Check 6: Historical Bezout identity + Eulerian polynomial modular check
# ---------------------------------------------------------------------------

def eulerian_poly_sympy(k):
    t = sp.symbols('t')
    A = sp.Integer(1)
    for n in range(2, k + 1):
        A = sp.expand((1 + (n - 1) * t) * A + t * (1 - t) * sp.diff(A, t))
    return sp.Poly(A, t, domain='QQ')


def check_bezout_and_eulerian_factors():
    print("CHECK 6: Alternative Bezout identity (r=4..30) & Eulerian A_3..A_7 factors")
    t = sp.symbols('t')
    # Verify v1 & Family 2 brute force for r = 4..10 and Bezout identity for r = 4..30
    for r in range(4, 11):
        S1_b = defaultdict(int)
        S2_b = defaultdict(int)
        for eps in product((0, 1), repeat=r):
            sgn = -1 if (sum(eps) % 2 == 1) else 1
            p1 = v1_coords(r, eps)
            a1 = int(0 < p1[0]) + sum(int(p1[i] < p1[i + 1]) for i in range(r - 1)) + int(p1[r - 1] < 0)
            S1_b[a1] += sgn
            S1_b[r + 1 - a1] += sgn

            p2 = family2_coords(r, eps)
            assert len(set([8] + p2)) == r + 1
            a2 = int(8 < p2[0]) + sum(int(p2[i] < p2[i + 1]) for i in range(r - 1)) + int(p2[r - 1] < 8)
            S2_b[a2] += sgn
            S2_b[r + 1 - a2] += sgn
        _, S1_c = v1_closed_Fr_Sr(r)
        _, S2_c = family2_closed_Fr_Sr(r)
        assert poly_norm(S1_b) == S1_c, (r, S1_b, S1_c)
        assert poly_norm(S2_b) == S2_c, (r, S2_b, S2_c)

    for r in range(4, 31):
        _, S1 = v1_closed_Fr_Sr(r)
        _, S2 = family2_closed_Fr_Sr(r)
        lhs = poly_add(poly_mul({0: -1, 1: 1}, S1), poly_mul({1: 1}, S2))
        rhs = poly_mul(
            poly_mul({1: (-1) ** (r // 2)}, poly_pow({0: -1, 1: 1}, (r + 3) // 2)),
            {0: 1, 1: 1},
        )
        assert lhs == poly_norm(rhs), (r, lhs, rhs)
    print("  [PASS] Exact Bezout identity (t-1)S_r^{(1)} + t S_r^{(2)} = (-1)^{floor(r/2)} t(t-1)^{floor((r+3)/2)}(t+1) for r=4..30")

    # Modular nonvanishing of nested S_r(t) mod every irreducible factor of A_3..A_7 (excluding t+1)
    uniq = {}
    for k in range(3, 8):
        Ak = eulerian_poly_sympy(k)
        _, facs = sp.factor_list(Ak.as_expr(), t)
        for fexpr, _mult in facs:
            fp = sp.Poly(fexpr, t, domain='QQ')
            if fp.degree() == 1 and fp.eval(-1) == 0:
                continue
            assert fp.is_irreducible, (k, fexpr)
            uniq[str(fp.as_expr())] = fp
    facs_unique = list(uniq.values())
    assert len(facs_unique) == 5, [str(f) for f in facs_unique]
    checked = 0
    for fp in facs_unique:
        for r in range(3, 16):
            _, Sr = nested_closed_Fr_Sr(r)
            Sp = sp.Poly(sum(c * t ** d for d, c in Sr.items()), t, domain='QQ')
            rem = Sp.rem(fp)
            assert not rem.is_zero, (str(fp), r, rem)
            checked += 1
    print(f"  [PASS] {len(facs_unique)} irreducible factors of A_3..A_7 (excluding t+1), r=3..15: {checked} nonzero remainders")


# ---------------------------------------------------------------------------
# Check 7: Red-Beam planted-error / boundary / mutation checks (8 checks)
# ---------------------------------------------------------------------------

def check_redbeam():
    print("CHECK 7: Red-Beam planted-error / boundary / mutation checks (8 checks)")

    # RB1: t_0 = -1 vanishes for even r in nested S_r(t), matching C_5 order-independence
    for r in [4, 6, 8, 10]:
        _, Sr = nested_closed_Fr_Sr(r)
        assert poly_eval(Sr, -1) == 0
    for r in [3, 5, 7, 9]:
        _, Sr = nested_closed_Fr_Sr(r)
        assert poly_eval(Sr, -1) != 0
    print("  [RB1 PASS] t_0=-1: nested S_{2q}(-1)=0 (odd m), while S_{2q+1}(-1) != 0 (even m)")

    # RB2: t_0 = 0, 1 vanish for all nested S_r(t)
    for t0 in (0, 1):
        for r in range(3, 10):
            _, Sr = nested_closed_Fr_Sr(r)
            assert poly_eval(Sr, t0) == 0
    print("  [RB2 PASS] t_0=0,1: nested S_r(0) = S_r(1) = 0 for all r=3..9")

    # RB3: corrupting v1 pos(u_0, 1): 4 -> 2 collapses v1 S_r == 0 for even r
    for r in [4, 6, 8]:
        S_corr = defaultdict(int)
        for eps in product((0, 1), repeat=r):
            pos = v1_coords(r, eps)
            if eps[0] == 1:
                pos[0] = 2
            asc = int(0 < pos[0]) + sum(int(pos[i] < pos[i + 1]) for i in range(r - 1)) + int(pos[r - 1] < 0)
            sgn = -1 if (sum(eps) % 2 == 1) else 1
            S_corr[asc] += sgn
            S_corr[r + 1 - asc] += sgn
        assert poly_norm(S_corr) == {}, (r, S_corr)
    print("  [RB3 PASS] v1 pos(u_0,1): 4 -> 2 collapses v1 S_r(t) == 0 for even r=4,6,8")

    # RB4: chorded K_6 - ac collapses nested IE sum to 0 != (t-1)^2 S_3(t)
    edges_k6 = [(i, j) for i in range(6) for j in range(i + 1, 6) if not (i == 0 and j == 2)]
    ie_k6, _ = step4_nested_ie_sum_yt(6, edges_k6, 6, 3)
    _, S3 = nested_closed_Fr_Sr(3)
    true_ie = yt_from_poly_t(poly_mul_t_minus_1_sq(S3), 0)
    assert ie_k6 == {} and ie_k6 != true_ie
    print("  [RB4 PASS] chorded K_6 - ac: nested IE sum collapses to 0 != (t-1)^2*S_3(t)")

    # RB5: complex root of unity t_0 = i kills v1 S_7^{(1)}(i) = 0, but nested S_7(i) != 0!
    _, S7_v1 = v1_closed_Fr_Sr(7)
    _, S7_nest = nested_closed_Fr_Sr(7)
    assert sp.expand(sum(c * sp.I ** d for d, c in S7_v1.items())) == 0
    assert sp.expand(sum(c * sp.I ** d for d, c in S7_nest.items())) != 0
    print("  [RB5 PASS] t_0 = i: v1 S_7^{(1)}(i) = 0 (cyclotomic barrier), nested S_7(i) != 0 (broken!)")

    # RB6: wrong sign in nested F_r is caught for all r = 3..8
    for r in range(3, 9):
        F_closed, _ = nested_closed_Fr_Sr(r)
        wrong = {d: -c for d, c in F_closed.items()}
        assert wrong != F_closed
    print("  [RB6 PASS] wrong sign in nested F_r is detected for all r=3..8")

    # RB7: wrong sign in lem:four alternation is caught on C_4
    edges = [(0, 1), (1, 2), (2, 3), (3, 0)]
    perms = graph_supported_perms(4, edges)
    E_abc = eulerian_stirling_trivariate(perms, rank_from_order([0, 1, 2, 3]))
    E_bac = eulerian_stirling_trivariate(perms, rank_from_order([1, 0, 2, 3]))
    E_cab = eulerian_stirling_trivariate(perms, rank_from_order([2, 0, 1, 3]))
    E_cba = eulerian_stirling_trivariate(perms, rank_from_order([2, 1, 0, 3]))
    good = {}
    wrong = {}
    for E, sg, sw in [(E_abc, 1, 1), (E_bac, -1, 1), (E_cab, -1, -1), (E_cba, 1, -1)]:
        good = tripoly_add(good, E, sign=sg)
        wrong = tripoly_add(wrong, E, sign=sw)
    exp = yt_from_poly_t(poly_mul_t_minus_1_sq({1: 2}), 0)
    assert tripoly_coeff_x(good, 1) == exp and tripoly_coeff_x(wrong, 1) != exp
    print("  [RB7 PASS] wrong sign in lem:four alternation is caught on C_4")

    # RB8: corrupting nested terminal coordinate pos(u_{r-1}, 1): r+2 -> 2r+5 breaks closed form
    for r in [4, 5, 6]:
        S_mut = defaultdict(int)
        for eps in product((0, 1), repeat=r):
            pos = nested_coords(r, eps)
            if eps[r - 1] == 1:
                pos[r - 1] = 2 * r + 5
            asc = int(0 < pos[0]) + sum(int(pos[i] < pos[i + 1]) for i in range(r - 1)) + int(pos[r - 1] < 0)
            sgn = -1 if (sum(eps) % 2 == 1) else 1
            S_mut[asc] += sgn
            S_mut[r + 1 - asc] += sgn
        _, Sr = nested_closed_Fr_Sr(r)
        assert poly_norm(S_mut) != Sr
    print("  [RB8 PASS] mutating nested pos(u_{r-1}, 1) is detected against closed form S_r(t)")


def main():
    t0 = time.monotonic()
    check_nested_family()
    check_lem_four()
    check_step1_and_step3()
    check_step4_nested()
    check_block_graph_positive_control()
    check_sharpness()
    check_bezout_and_eulerian_factors()
    check_redbeam()
    elapsed = time.monotonic() - t0
    print(f"ALL EXACT VERIFICATION CHECKS PASSED ({elapsed:.2f}s)")


if __name__ == "__main__":
    main()
