# Yaqubi–Mirzavaziri Eulerian Block Graphs

Complete resolution of **Open Question 1** of D. Yaqubi and M. Mirzavaziri, *Excedances of graph-supported permutations and the order of the vertices* (`arXiv:2612.39302v1`, December 2026), for **all real** $`t_0 \in \mathbb{R} \setminus \{0, 1, -1\}`$.

## Main Theorem

Let $`t_0 \in \mathbb{R} \setminus \{0, 1, -1\}`$. For every finite simple undirected graph $`G = (V, E)`$, the specialized Eulerian–Stirling polynomial

```math
\mathcal{E}_{G,<}(x, 1, t_0) = \sum_{\sigma \in \mathcal{S}(G)} x^{\mathrm{cyc}(\sigma)}\, t_0^{\mathrm{exc}_<(\sigma)}
```

is independent of the linear order $<$ on $V$ **if and only if** every block of $G$ is complete.

Since every real zero $`t_0 \neq -1`$ of an Eulerian polynomial $`A_k(t)`$ satisfies $`t_0 \notin \{0, 1, -1\}`$ (as $`A_k(0) = 1`$, $`A_k(1) \neq 0`$, and the only real root of unity is $`\pm 1`$), this settles Open Question 1 **simultaneously for every real root $`t_0 \neq -1`$ of every Eulerian polynomial $`A_k(t)`$**, including $`t_0 = -2 \pm \sqrt{3}`$ of $`A_3(t) = 1 + 4t + t^2`$. The exclusion of $`t_0 = -1`$ is sharp: $`C_5`$ is order-independent at $t_0 = -1$. The proof also covers every complex $`t_0 \in \mathbb{C} \setminus \{0, 1, -1\}`$ that is not a root of unity.

## Proof Summary (15 lines)

1. **If direction.** If every block is complete, Proposition `prop:block` of `arXiv:2612.39302v1` gives order-independence and the explicit clique-partition formula in $`\mathbb{Z}[x, y, t]`$.
2. **Step 1 (base case $`m = 4`$).** A 4-cycle not inducing $`K_4`$ yields an induced path $a - b - c$ with $ac \notin E$; Lemma `lem:four` at coefficient $`x^{n-3}`$ gives $`0 = 2 N_4\, t_0 (t_0 - 1)^2`$ with $`N_4 \ge 1`$, contradicting $`t_0 \notin \{0, 1\}`$. Hence every 4-cycle induces $`K_4`$.
3. **Step 2 (chord induction).** If every cycle of length $4 \le \ell < m$ induces a clique, any chord $AB$ of an $m$-cycle splits it into two shorter cliques whose cross-pairs form 4-cycles, so the whole $m$-cycle induces $`K_m`$.
4. **Step 3 ($`m = 5`$).** On a chordless 5-cycle, Lemma `lem:four` yields $`P_<(t_0) = N_5\, t_0(1 + t_0) \neq 0`$ for $`t_0 \notin \{0, -1\}`$, contradiction.
5. **Step 4 (main lemma, $m \ge 6$, $r = m - 3$).** For a chordless $m$-cycle with internal set $T$, define $`2^r`$ explicit coordinate orders indexed by $`\epsilon \in \{0, 1\}^r`$; all coordinates are pairwise distinct.
6. The inclusion–exclusion sum $`S_r(t_0) = \sum_\epsilon (-1)^{|\epsilon|} P_{<_\epsilon}(t_0) = 0`$: flipping one bit cancels every $m$-cycle with $`T' \neq T`$ identically.
7. Chordlessness leaves a unique cycle $C$ on $T$, so $`0 = S_r(t_0) = F_r(t_0) + t_0^{r+1} F_r(t_0^{-1})`$, where $`F_r(t) = \sum_\epsilon (-1)^{|\epsilon|} t^{e_{<_\epsilon}(C)}`$.
8. The ascent transfer matrix for every edge $u_i \to u_{i+1}$ is $`M = \begin{pmatrix} t & -t \\ 1 & -t \end{pmatrix}`$, with $`v_0 = (1, -t)`$ and $`w = (0, 1 - t)^{\mathsf{T}}`$.
9. Exact multiplication gives $`M^2 = t(t - 1) I_2`$, $`v_0 w = t(t - 1)`$, and $`v_0 M w = -t(t - 1)^2`$.
10. For odd $r = 2q + 1$ ($q \ge 1$): $`F_{2q+1}(t) = -t^q (t - 1)^{q+1}`$ and $`S_{2q+1}(t) = -t(t - 1)^{q+1}\bigl(t^{q-1} + (-1)^{q+1}\bigr)`$.
11. For even $r = 2q$ ($q \ge 2$): $`F_{2q}(t) = t^q (t - 1)^q`$ and $`S_{2q}(t) = t(t - 1)^q\bigl(t^{q-1} + (-1)^q\bigr)`$.
12. In all four parity cases, $`S_r(t_0) = 0`$ forces $`t_0 \in \{0, 1, -1\}`$; hence $`S_r(t_0) \neq 0`$ for every $`t_0 \in \mathbb{R} \setminus \{0, 1, -1\}`$, contradiction.
13. Thus $G$ has no chordless cycle of any length $m \ge 4$; combined with Steps 1–2, every cycle induces a clique.
14. In any 2-connected block with at least 3 vertices, every pair of vertices lies on a cycle and is therefore adjacent, so the block is complete.
15. Every remaining block is $`K_1`$ or $`K_2`$, hence all blocks are complete. The proof uses only Proposition `prop:block` and Lemma `lem:four` of `arXiv:2612.39302v1`. **QED**

## Verification

| Gate | Exact check | Result |
| --- | --- | --- |
| Lean 4 formalization | Standalone zero-Mathlib file `lean/YaqubiEulerianQ1.lean` with `set_option autoImplicit false`; audited for forbidden tokens and exhaustive `#print axioms` | **PASS**: 103 theorems checked, 0 warnings, 0 sorrys, 0 custom axioms, 0 `native_decide` |
| Exact Python verifier | `verify/verify_yaqubi_q1.py`: symbolic $`M^2 = t(t - 1) I_2`$, closed forms vs $`2^r`$ sums for $r = 3 \dots 12$; full raw $`\mathcal{S}(G)`$ check of `lem:four`; Steps 1, 3, 4 on $`C_4 \dots C_8`$, $`K_4 - e`$, $`K_{2,3}`$, $`H_1`$ ($n = 9$, 8 six-cycles through $0 - 1 - 2$), $`H_2`$ ($n = 10$, 8 seven-cycles through $0 - 1 - 2$); block graph positive control $`K_4 +_v K_3`$ over all 720 orders; nonvanishing modulo 5 irreducible factors of $`A_3 \dots A_7`$ (excluding $t + 1$) for $r = 3 \dots 15$; 7 Red-Beam planted-error checks | **PASS** in under 1 second with pure exact integer/SymPy arithmetic |
| One-command replay | `bash verify/replay.sh` runs the Lean compile/audit and the exact Python verifier | **exit 0 iff all checks pass** |

## Reproduce

```bash
bash verify/replay.sh
```

Requirements: `lean` (Lean 4) and `python3` with `sympy`.

## Repository Layout

- `PROOF.md` — complete self-contained proof of Steps 1–5 for all real $`t_0 \notin \{0, 1, -1\}`$.
- `lean/YaqubiEulerianQ1.lean` — standalone Lean 4 formalization of the algebraic and chord-induction pillars.
- `verify/verify_yaqubi_q1.py` — exact integer/SymPy verifier (symbolic identities, raw $`\mathcal{S}(G)`$ enumeration, modular nonvanishing, Red-Beam mutation checks).
- `verify/audit_lean.py` — deterministic Lean 4 audit gate (forbidden tokens, `autoImplicit`, exhaustive `#print axioms`, anti-vacuity).
- `verify/replay.sh` — one-command replay of all checks.
- `SPEC.lock.md` — frozen definitions and conventions taken from `arXiv:2612.39302v1`.
- `DECISION_CARD.md` — concise record of convention choices.
- `LICENSE` — MIT License, Copyright (c) 2026 Pranav Bijwe.

## Transparent AI Disclosure

Sole human author: **Pranav Bijwe** (MIT License). This repository was produced with AI systems under his direction:

- **Gemini 4 Neon**: orchestration, the all-real $`t_0`$ inclusion–exclusion and transfer-matrix proof, and the isolated 5-Gate Blind Skeptical Referee verification.
- **DeepSeek**: initial exploration, Lean 4 formalization, and verification packaging.

Pranav Bijwe did not manually read the source papers by hand. Every mathematical claim is backed by the machine-checked Lean 4 formalization and the exact verification script in this repository.
