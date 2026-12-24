#!/usr/bin/env python3
"""
Exact, self-contained verifier for the resolution of Yaqubi & Mirzavaziri
Open Question 1 (arXiv:2612.39302v1) for all real t_0 in R \\ {0, 1, -1}.

All decisions are made with exact integer / Fraction / SymPy arithmetic.
No floating point numbers are used anywhere in this file.

Checks:
  1. Symbolic transfer matrix M^2 = t(t-1) I_2, exact F_r(t), S_r(t) closed
     forms vs brute-force 2^r alternating sums for r = 3..12 (m = 6..15).
  2. Full raw S(G) verification of lemma lem:four on small graphs.
  3. Raw S(G) verification of Step 1 (m = 4), Step 3 (m = 5), and the Step 4
     inclusion-exclusion sum on C_6, C_7, C_8 and multi-cycle graphs H_1, H_2.
  4. Positive control: block graph K_4 +_v K_3 is order-independent over all
     6! = 720 linear orders.
  5. Nonvanishing of S_r(t_0) modulo every irreducible factor of A_3..A_7
     (excluding t + 1) for all r = 3..15.
  6. Seven Red-Beam planted-error / boundary / mutation checks.
"""

from collections import defaultdict
from itertools import permutations, product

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


def poly_str(p):
    if not p:
        return "0"
    terms = []
    for d in sorted(p):
        c = p[d]
        if d == 0:
            terms.append(f"{c}")
        elif d == 1:
            terms.append(f"{c}*t")
        else:
            terms.append(f"{c}*t^{d}")
    return " + ".join(terms).replace("+ -", "- ")


# ---------------------------------------------------------------------------
# Exact bivariate polynomials in Z[x, t], represented as {(dx, dt): coeff}
# ---------------------------------------------------------------------------

def bipoly_add(a, b, sign=1):
    res = dict(a)
    for k, c in b.items():
        res[k] = res.get(k, 0) + sign * c
    return {k: c for k, c in res.items() if c != 0}


def bipoly_coeff_x(bp, deg_x):
    return poly_norm({dt: c for (dx, dt), c in bp.items() if dx == deg_x})


# ---------------------------------------------------------------------------
# Raw graph-supported permutation enumerator S(G)
# ---------------------------------------------------------------------------

def graph_supported_perms(n, edges):
    """All sigma in S(G) as (perm_tuple, number_of_cycles)."""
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
            for i in range(n):
                if not seen[i]:
                    cyc += 1
                    cur = i
                    while not seen[cur]:
                        seen[cur] = True
                        cur = perm[cur]
            out.append((tuple(perm), cyc))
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


def eulerian_stirling_poly(perms, rank_of):
    """E_{G,<}(x, 1, t) as {(cycles, ascents): coefficient}."""
    bp = defaultdict(int)
    for perm, cyc in perms:
        exc = 0
        for v, pv in enumerate(perm):
            if rank_of[v] < rank_of[pv]:
                exc += 1
        bp[(cyc, exc)] += 1
    return {k: c for k, c in bp.items() if c != 0}


def alt_four_coeff(perms, n, a, b, c, below, above, deg_x):
    """
    Exact [x^{deg_x}](E_abc - E_bac - E_cab + E_cba), where a,b,c are inserted
    consecutively at a cut of the order on W\\{z}: 'below' (lowest to highest)
    lies below the cut and 'above' lies above it.
    """
    alt = {}
    for trip, sgn in [((a, b, c), 1), ((b, a, c), -1),
                      ((c, a, b), -1), ((c, b, a), 1)]:
        order = list(below) + list(trip) + list(above)
        assert len(order) == n and len(set(order)) == n
        rank = rank_from_order(order)
        E = eulerian_stirling_poly(perms, rank)
        alt = bipoly_add(alt, E, sign=sgn)
    return bipoly_coeff_x(alt, deg_x)


def split_coords(coords_no_z):
    below = sorted([v for v, c in coords_no_z.items() if c < 0],
                   key=lambda v: coords_no_z[v])
    above = sorted([v for v, c in coords_no_z.items() if c > 0],
                   key=lambda v: coords_no_z[v])
    return below, above


# ---------------------------------------------------------------------------
# Closed forms from the proof (exact in Z[t])
# ---------------------------------------------------------------------------

def closed_form_Fr_Sr(r):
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
    return F, S


def step4_coords(r, eps):
    pos = [0] * r
    pos[0] = -1 if eps[0] == 0 else 4
    for i in range(1, r - 1):
        pos[i] = 2 * i + 1 if eps[i] == 0 else 2 * i + 4
    pos[r - 1] = 2 * r - 1 if eps[r - 1] == 0 else -2
    return pos


# ---------------------------------------------------------------------------
# Check 1: symbolic transfer matrix + brute force r = 3..12
# ---------------------------------------------------------------------------

def check_transfer_matrix_and_bruteforce():
    print("CHECK 1: exact transfer matrix, F_r, S_r vs brute force r=3..12")
    t = sp.symbols('t')
    M = sp.Matrix([[t, -t], [1, -t]])
    v0 = sp.Matrix([[1, -t]])
    w = sp.Matrix([[0], [1 - t]])
    assert sp.expand(M * M - t * (t - 1) * sp.eye(2)) == sp.zeros(2, 2)
    assert sp.expand((v0 * w)[0] - t * (t - 1)) == 0
    assert sp.expand((v0 * M * w)[0] + t * (t - 1) ** 2) == 0

    for r in range(3, 13):
        F_brute = defaultdict(int)
        S_brute = defaultdict(int)
        for eps in product((0, 1), repeat=r):
            pos = step4_coords(r, eps)
            assert len(set([0] + pos)) == r + 1, (r, eps, pos)
            assert min(pos) > -10, (r, eps, pos)
            asc = int(0 < pos[0])
            for i in range(r - 1):
                asc += int(pos[i] < pos[i + 1])
            asc += int(pos[r - 1] < 0)
            sgn = -1 if (sum(eps) % 2 == 1) else 1
            F_brute[asc] += sgn
            S_brute[asc] += sgn
            S_brute[r + 1 - asc] += sgn
        F_brute = poly_norm(F_brute)
        S_brute = poly_norm(S_brute)
        F_closed, S_closed = closed_form_Fr_Sr(r)
        assert F_brute == poly_norm(F_closed), (r, F_brute, F_closed)
        assert S_brute == poly_norm(S_closed), (r, S_brute, S_closed)

        # SymPy direct product v0 M^{r-2} w and S = F(t) + t^{r+1} F(1/t)
        Fsym = sp.expand((v0 * (M ** (r - 2)) * w)[0])
        Fsym_dict = poly_norm({d: int(c) for (d,), c in
                               sp.Poly(Fsym, t, domain='ZZ').as_dict().items()})
        assert Fsym_dict == F_closed, (r, Fsym_dict, F_closed)
        Ssym = sp.expand(Fsym + t ** (r + 1) * Fsym.subs(t, 1 / t))
        Ssym_dict = poly_norm({d: int(c) for (d,), c in
                               sp.Poly(sp.expand(Ssym), t, domain='ZZ').as_dict().items()})
        assert Ssym_dict == poly_norm(S_closed), (r, Ssym_dict, S_closed)
    print("  [PASS] M^2 = t(t-1) I_2; F_r, S_r match 2^r sums and SymPy products for r=3..12")


# ---------------------------------------------------------------------------
# Check 2: raw S(G) full verification of lem:four
# ---------------------------------------------------------------------------

def verify_lem_four_full(name, n, edges, a, b, c, others_order):
    perms = graph_supported_perms(n, edges)
    words = [((a, b, c), 1), ((b, a, c), -1),
             ((c, a, b), -1), ((c, b, a), 1)]
    lhs = {}
    rank_base = rank_from_order(list((a, b, c)) + list(others_order))
    for trip, sgn in words:
        rank = rank_from_order(list(trip) + list(others_order))
        E = eulerian_stirling_poly(perms, rank)
        lhs = bipoly_add(lhs, E, sign=sgn)

    rhs_sum = defaultdict(int)
    for perm, cyc in perms:
        type1 = (perm[a] == b and perm[b] == c)
        type2 = (perm[c] == b and perm[b] == a)
        if not (type1 or type2):
            continue
        excl = {a, b} if type1 else {c, b}
        e = 0
        for v in range(n):
            if v in excl:
                continue
            # every non-displayed arc has an endpoint outside {a,b,c};
            # evaluate under all four words to confirm word-independence
            e += int(rank_base[v] < rank_base[perm[v]])
        for trip, _ in words:
            rankw = rank_from_order(list(trip) + list(others_order))
            ew = 0
            for v in range(n):
                if v in excl:
                    continue
                ew += int(rankw[v] < rankw[perm[v]])
            assert ew == e
        rhs_sum[(cyc, e)] += 1

    rhs = {}
    for (dx, dt), val in rhs_sum.items():
        for shift, coef in [(0, 1), (1, -2), (2, 1)]:
            rhs[(dx, dt + shift)] = rhs.get((dx, dt + shift), 0) + val * coef
    rhs = {k: v for k, v in rhs.items() if v != 0}
    assert lhs == rhs, (name, lhs, rhs)
    print(f"  [PASS] lem:four full raw identity on {name} (|S(G)|={len(perms)})")


def check_lem_four():
    print("CHECK 2: raw S(G) verification of lemma lem:four")
    verify_lem_four_full("C_4", 4, [(0, 1), (1, 2), (2, 3), (3, 0)],
                         0, 1, 2, [3])
    k4e = [(0, 1), (0, 3), (1, 2), (1, 3), (2, 3)]
    verify_lem_four_full("K_4 - e", 4, k4e, 0, 1, 2, [3])
    k23 = [(0, 1), (0, 3), (0, 4), (2, 1), (2, 3), (2, 4)]
    verify_lem_four_full("K_{2,3}", 5, k23, 0, 1, 2, [3, 4])
    verify_lem_four_full("C_5", 5, [(i, (i + 1) % 5) for i in range(5)],
                         0, 1, 2, [3, 4])
    verify_lem_four_full("C_6", 6, [(i, (i + 1) % 6) for i in range(6)],
                         0, 1, 2, [3, 4, 5])


# ---------------------------------------------------------------------------
# Check 3: raw S(G) Step 1, Step 3, Step 4 inclusion-exclusion
# ---------------------------------------------------------------------------

def check_step1():
    print("CHECK 3a: raw S(G) Step 1 (m=4) on C_4, K_4-e, K_{2,3}")
    cases = [
        ("C_4", 4, [(0, 1), (1, 2), (2, 3), (3, 0)], 1),
        ("K_4 - e", 4, [(0, 1), (0, 3), (1, 2), (1, 3), (2, 3)], 1),
        ("K_{2,3}", 5, [(0, 1), (0, 3), (0, 4), (2, 1), (2, 3), (2, 4)], 2),
    ]
    for name, n, edges, N4 in cases:
        perms = graph_supported_perms(n, edges)
        W = [v for v in range(n) if v not in (0, 1, 2)]
        expected = poly_mul_t_minus_1_sq({1: 2 * N4})
        checked = 0
        for ordW in permutations(W):
            for cut in range(len(W) + 1):
                coeff = alt_four_coeff(perms, n, 0, 1, 2,
                                       ordW[:cut], ordW[cut:], n - 3)
                assert coeff == expected, (name, ordW, cut, coeff, expected)
                checked += 1
        print(f"  [PASS] {name}: [x^{{n-3}}] lem:four = 2*{N4}*t*(t-1)^2 on {checked} orders")


def check_step3():
    print("CHECK 3b: raw S(G) Step 3 (m=5) on C_5")
    edges = [(i, (i + 1) % 5) for i in range(5)]
    perms = graph_supported_perms(5, edges)
    expected = poly_mul_t_minus_1_sq({1: 1, 2: 1})  # (t-1)^2 * t(1+t)
    W = [3, 4]
    checked = 0
    for ordW in permutations(W):
        for cut in range(len(W) + 1):
            coeff = alt_four_coeff(perms, 5, 0, 1, 2,
                                   ordW[:cut], ordW[cut:], 5 - 5 + 1)
            assert coeff == expected, (ordW, cut, coeff, expected)
            checked += 1
    print(f"  [PASS] C_5: [x^1] lem:four = (t-1)^2*t*(1+t) on {checked} orders")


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


def step4_ie_sum(n, edges, m, r):
    perms = graph_supported_perms(n, edges)
    ie = {}
    for eps in product((0, 1), repeat=r):
        pos = step4_coords(r, eps)
        coords = {'z': 0}
        for i in range(r):
            coords[3 + i] = pos[i]
        for j, v in enumerate(range(3 + r, n)):
            coords[v] = -11 - j
        vals = list(coords.values())
        assert len(set(vals)) == len(vals), (n, m, eps, coords)
        coords_no_z = {v: c for v, c in coords.items() if v != 'z'}
        below, above = split_coords(coords_no_z)
        coeff = alt_four_coeff(perms, n, 0, 1, 2, below, above, n - m + 1)
        sgn = -1 if (sum(eps) % 2 == 1) else 1
        ie = poly_add(ie, coeff, sign=sgn)
    return poly_norm(ie), len(perms)


def check_step4():
    print("CHECK 3c: raw S(G) Step 4 inclusion-exclusion on C_6, C_7, C_8, H_1, H_2")
    # Single cycles
    for m in [6, 7, 8]:
        r = m - 3
        edges = [(i, (i + 1) % m) for i in range(m)]
        ie, ns = step4_ie_sum(m, edges, m, r)
        _, Sr = closed_form_Fr_Sr(r)
        expected = poly_mul_t_minus_1_sq(Sr)
        assert ie == expected, (m, ie, expected)
        print(f"  [PASS] C_{m} (r={r}, |S|={ns}): 2^{r} IE sum = (t-1)^2*S_{r}(t)")

    # Multi-cycle H_1: n=9, 8 six-cycles through 0-1-2
    edges_H1 = [
        (0, 1), (1, 2),
        (2, 3), (2, 6),
        (3, 4), (3, 7), (6, 4), (6, 7),
        (4, 5), (4, 8), (7, 5), (7, 8),
        (5, 0), (8, 0),
    ]
    c6_h1 = count_cycles_len(9, edges_H1, 6, require_path=(0, 1, 2))
    assert c6_h1 == 8, c6_h1
    ie_h1, ns_h1 = step4_ie_sum(9, edges_H1, 6, 3)
    _, S3 = closed_form_Fr_Sr(3)
    expected_h1 = poly_mul_t_minus_1_sq(S3)
    assert ie_h1 == expected_h1, (ie_h1, expected_h1)
    print(f"  [PASS] H_1 (n=9, |S|={ns_h1}, {c6_h1} six-cycles through 0-1-2): "
          f"all 7 extra T' != T cancel")

    # Multi-cycle H_2: n=10, 8 seven-cycles through 0-1-2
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
    ie_h2, ns_h2 = step4_ie_sum(10, edges_H2, 7, 4)
    _, S4 = closed_form_Fr_Sr(4)
    expected_h2 = poly_mul_t_minus_1_sq(S4)
    assert ie_h2 == expected_h2, (ie_h2, expected_h2)
    print(f"  [PASS] H_2 (n=10, |S|={ns_h2}, {c7_h2} seven-cycles through 0-1-2): "
          f"all 7 extra T' != T cancel")


# ---------------------------------------------------------------------------
# Check 4: positive control block graph K_4 +_v K_3 over all 720 orders
# ---------------------------------------------------------------------------

def check_block_graph_positive_control():
    print("CHECK 4: positive control block graph K_4 +_v K_3 over all 720 orders")
    edges = [
        (0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3),  # K_4 on {0,1,2,3}
        (3, 4), (3, 5), (4, 5),                          # K_3 on {3,4,5}
    ]
    perms = graph_supported_perms(6, edges)
    assert len(perms) > 0
    polys = set()
    for order in permutations(range(6)):
        rank = rank_from_order(order)
        E = eulerian_stirling_poly(perms, rank)
        polys.add(tuple(sorted(E.items())))
    assert len(polys) == 1, len(polys)
    print(f"  [PASS] K_4 +_v K_3 (n=6, |S|={len(perms)}): identical E_{{G,<}}(x,1,t) "
          f"over all 720 orders")


# ---------------------------------------------------------------------------
# Check 5: exact nonvanishing modulo every irreducible factor of A_3..A_7
# ---------------------------------------------------------------------------

def eulerian_poly_sympy(k):
    t = sp.symbols('t')
    A = sp.Integer(1)
    for n in range(2, k + 1):
        A = sp.expand((1 + (n - 1) * t) * A + t * (1 - t) * sp.diff(A, t))
    return sp.Poly(A, t, domain='QQ')


def check_modular_nonvanishing():
    print("CHECK 5: exact nonvanishing of S_r(t) mod irreducible factors of A_3..A_7")
    t = sp.symbols('t')
    factors = []
    for k in range(3, 8):
        Ak = eulerian_poly_sympy(k)
        _, facs = sp.factor_list(Ak.as_expr(), t)
        for fexpr, _mult in facs:
            fp = sp.Poly(fexpr, t, domain='QQ')
            if fp.degree() == 1 and fp.eval(-1) == 0:
                continue  # exclude t + 1
            assert fp.is_irreducible, (k, fexpr)
            factors.append((k, fp))
    # Deduplicate identical factors (expected: t^2+4t+1, t^2+10t+1,
    # A_5 quartic, A_6/t+1 quartic, A_7 sextic)
    uniq = {}
    for k, fp in factors:
        uniq[str(fp.as_expr())] = fp
    facs_unique = list(uniq.values())
    assert len(facs_unique) == 5, [str(f) for f in facs_unique]
    checked = 0
    for fp in facs_unique:
        for r in range(3, 16):
            _, Sr = closed_form_Fr_Sr(r)
            Sp = sp.Poly(sum(c * t ** d for d, c in Sr.items()), t, domain='QQ')
            rem = Sp.rem(fp)
            assert not rem.is_zero, (str(fp), r, rem)
            checked += 1
    print(f"  [PASS] {len(facs_unique)} irreducible factors (excluding t+1), "
          f"r=3..15: {checked} nonzero remainders")


# ---------------------------------------------------------------------------
# Check 6: Red-Beam planted-error / boundary / mutation checks (>= 6)
# ---------------------------------------------------------------------------

def redbeam_1_t_minus_1_c5():
    edges = [(i, (i + 1) % 5) for i in range(5)]
    perms = graph_supported_perms(5, edges)
    seen = set()
    for order in permutations(range(5)):
        rank = rank_from_order(order)
        E = eulerian_stirling_poly(perms, rank)
        px = defaultdict(int)
        for (cyc, exc), c in E.items():
            px[cyc] += c * ((-1) ** exc)
        seen.add(tuple(sorted((k, v) for k, v in px.items() if v != 0)))
    assert len(seen) == 1, len(seen)
    for r in [4, 6, 8]:
        _, Sr = closed_form_Fr_Sr(r)
        assert poly_eval(Sr, -1) == 0
    print("  [RB1 PASS] t_0=-1: C_5 is order-independent on all 120 orders; S_{2q}(-1)=0")


def redbeam_2_t0_0_and_1():
    edges = [(0, 1), (1, 2), (2, 3), (3, 0)]
    perms = graph_supported_perms(4, edges)
    for t0 in (0, 1):
        seen = set()
        for order in permutations(range(4)):
            rank = rank_from_order(order)
            E = eulerian_stirling_poly(perms, rank)
            px = defaultdict(int)
            for (cyc, exc), c in E.items():
                px[cyc] += c * (t0 ** exc)
            seen.add(tuple(sorted((k, v) for k, v in px.items() if v != 0)))
        assert len(seen) == 1, (t0, len(seen))
        for r in range(3, 9):
            _, Sr = closed_form_Fr_Sr(r)
            assert poly_eval(Sr, t0) == 0
    print("  [RB2 PASS] t_0=0,1: C_4 order-independent on all 24 orders; S_r(0)=S_r(1)=0")


def redbeam_3_pos_corruption():
    even_zero = []
    for r in range(3, 9):
        S_corr = defaultdict(int)
        for eps in product((0, 1), repeat=r):
            pos = step4_coords(r, eps)
            if eps[0] == 1:
                pos[0] = 2  # corrupt 4 -> 2
            asc = int(0 < pos[0])
            for i in range(r - 1):
                asc += int(pos[i] < pos[i + 1])
            asc += int(pos[r - 1] < 0)
            sgn = -1 if (sum(eps) % 2 == 1) else 1
            S_corr[asc] += sgn
            S_corr[r + 1 - asc] += sgn
        if r % 2 == 0:
            assert poly_norm(S_corr) == {}, (r, poly_norm(S_corr))
            even_zero.append(r)
    assert even_zero == [4, 6, 8], even_zero
    print("  [RB3 PASS] pos(u_0,1): 4 -> 2 collapses S_r(t) == 0 identically for even r=4,6,8")


def redbeam_4_chorded_k6_minus_ac():
    n = 6
    edges = [(i, j) for i in range(n) for j in range(i + 1, n)
             if not (i == 0 and j == 2)]
    perms = graph_supported_perms(n, edges)
    ie = {}
    for eps in product((0, 1), repeat=3):
        pos = step4_coords(3, eps)
        coords = {3: pos[0], 4: pos[1], 5: pos[2]}
        below, above = split_coords(coords)
        coeff = alt_four_coeff(perms, n, 0, 1, 2, below, above, n - 6 + 1)
        sgn = -1 if (sum(eps) % 2 == 1) else 1
        ie = poly_add(ie, coeff, sign=sgn)
    assert poly_norm(ie) == {}, poly_norm(ie)
    _, S3 = closed_form_Fr_Sr(3)
    true_ie = poly_mul_t_minus_1_sq(S3)
    assert true_ie != {} and ie != true_ie
    print("  [RB4 PASS] chorded K_6 - ac: IE sum collapses to 0 != (t-1)^2*S_3(t)")


def redbeam_5_root_of_unity():
    _, S7 = closed_form_Fr_Sr(7)
    expr = sum(c * sp.I ** d for d, c in S7.items())
    assert sp.expand(expr) == 0, sp.expand(expr)
    print("  [RB5 PASS] complex root of unity t_0=i: S_7(i) = 0 exactly")


def redbeam_6_wrong_sign_Fr():
    mismatches = 0
    for r in range(3, 9):
        Fb = defaultdict(int)
        for eps in product((0, 1), repeat=r):
            pos = step4_coords(r, eps)
            asc = int(0 < pos[0])
            for i in range(r - 1):
                asc += int(pos[i] < pos[i + 1])
            asc += int(pos[r - 1] < 0)
            sgn = -1 if (sum(eps) % 2 == 1) else 1
            Fb[asc] += sgn
        F_closed, _ = closed_form_Fr_Sr(r)
        assert poly_norm(Fb) == poly_norm(F_closed)
        wrong = {d: -c for d, c in F_closed.items()}
        if wrong != poly_norm(Fb):
            mismatches += 1
    assert mismatches == 6
    print("  [RB6 PASS] wrong sign in F_r is detected for all r=3..8 against brute force")


def redbeam_7_wrong_lem_four_sign():
    edges = [(0, 1), (1, 2), (2, 3), (3, 0)]
    perms = graph_supported_perms(4, edges)
    E_abc = eulerian_stirling_poly(perms, rank_from_order([0, 1, 2, 3]))
    E_bac = eulerian_stirling_poly(perms, rank_from_order([1, 0, 2, 3]))
    E_cab = eulerian_stirling_poly(perms, rank_from_order([2, 0, 1, 3]))
    E_cba = eulerian_stirling_poly(perms, rank_from_order([2, 1, 0, 3]))
    good_lhs = {}
    for E, sgn in [(E_abc, 1), (E_bac, -1), (E_cab, -1), (E_cba, 1)]:
        good_lhs = bipoly_add(good_lhs, E, sign=sgn)
    wrong_lhs = {}
    for E, sgn in [(E_abc, 1), (E_bac, 1), (E_cab, -1), (E_cba, -1)]:
        wrong_lhs = bipoly_add(wrong_lhs, E, sign=sgn)
    exp = poly_mul_t_minus_1_sq({1: 2})
    assert bipoly_coeff_x(good_lhs, 4 - 3) == exp
    assert bipoly_coeff_x(wrong_lhs, 4 - 3) != exp
    print("  [RB7 PASS] wrong sign in lem:four alternation is caught on C_4")


def check_redbeam():
    print("CHECK 6: Red-Beam planted-error / boundary checks (7 checks)")
    redbeam_1_t_minus_1_c5()
    redbeam_2_t0_0_and_1()
    redbeam_3_pos_corruption()
    redbeam_4_chorded_k6_minus_ac()
    redbeam_5_root_of_unity()
    redbeam_6_wrong_sign_Fr()
    redbeam_7_wrong_lem_four_sign()


def main():
    check_transfer_matrix_and_bruteforce()
    check_lem_four()
    check_step1()
    check_step3()
    check_step4()
    check_block_graph_positive_control()
    check_modular_nonvanishing()
    check_redbeam()
    print("ALL EXACT VERIFICATION CHECKS PASSED")


if __name__ == "__main__":
    main()
