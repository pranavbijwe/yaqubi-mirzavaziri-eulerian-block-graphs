# Yaqubi–Mirzavaziri Eulerian Block Graphs

Complete resolution of **Open Question 1** of D. Yaqubi and M. Mirzavaziri, *Excedances of graph-supported permutations and the order of the vertices* (`arXiv:2612.39302v1`, December 2026), strengthened to **all complex** $`t_0 \in \mathbb{C} \setminus \{0, 1, -1\}`$ and **all nonzero complex** $`y_0 \in \mathbb{C} \setminus \{0\}`$.

## Main Theorem

Let $`t_0 \in \mathbb{C} \setminus \{0, 1, -1\}`$ and $`y_0 \in \mathbb{C} \setminus \{0\}`$. For every finite simple undirected graph $`G = (V, E)`$, the specialized Eulerian–Stirling polynomial

```math
\mathcal{E}_{G,<}(x, y_0, t_0) = \sum_{\sigma \in \mathcal{S}(G)} x^{\mathrm{cyc}(\sigma)}\, y_0^{\mathrm{fix}(\sigma)}\, t_0^{\mathrm{exc}_<(\sigma)} \in \mathbb{C}[x]
```

is independent of the linear order $`\lt`$ on $`V`$ **if and only if** every block of $`G`$ is complete.

In particular, this settles Open Question 1 **simultaneously for every complex root $`t_0 \neq -1`$ of every Eulerian polynomial $`A_k(t)`$** (including $`t_0 = -2 \pm \sqrt{3}`$ of $`A_3(t) = 1 + 4t + t^2`$), as well as every non-real root of unity. Both exclusions are **sharp**: every odd cycle $`C_{2k+1}`$ ($`k \ge 2`$) is order-independent at $`t_0 = -1`$ for all $`x, y`$, every graph is order-independent at $`t_0 \in \{0, 1\}`$, and non-block graphs with no derangements (such as $`C_4 \sqcup K_1`$ or connected $`C_4`$ with a pendant edge) satisfy $`\mathcal{E}_{G,\lt}(x, 0, t_0) \equiv 0`$ at $`y_0 = 0`$.

## Proof Summary

1. **If direction.** If every block is complete, Proposition `prop:block` of `arXiv:2612.39302v1` gives order-independence identically in $`\mathbb{Z}[x, y, t]`$.
2. **Preliminaries (Coefficient extraction from Lemma `lem:four`).** For any induced $`P_3`$ ($`a - b - c`$, $`ac \notin E`$) whose shortest containing cycle has length $`k \ge 4`$, every permutation in Lemma `lem:four` has $`\mathrm{cyc}(\sigma) \le n - k + 1`$, with equality iff $`\sigma`$ is a single $`k`$-cycle through $`a - b - c`$ (in either orientation) plus $`n - k`$ fixed points (contributing $`y_0^{n-k}`$). Since $`y_0 \neq 0`$ and $`t_0 \neq 1`$, order-independence forces $`P_{\lt}(t_0) := \sum_{C' \ni a-b-c,\, |C'|=k} (t_0^{e_{\lt}(C')} + t_0^{k - 2 - e_{\lt}(C')}) = 0`$ for every linear order $`\lt`$ on $`W = (V \setminus \{a, b, c\}) \cup \{z\}`$.
3. **Step 1 ($`m = 4`$):** On a non-$`K_4`$ 4-cycle, $`0 = P_{\lt}(t_0) = 2 N_4 t_0`$ ($`N_4 \ge 1`$), contradicting $`t_0 \neq 0`$. Hence every 4-cycle induces $`K_4`$.
4. **Step 2 (Chord induction):** If every cycle of length $`4 \le \ell \lt m`$ induces a clique, any chord $`AB`$ of an $`m`$-cycle splits it into two shorter cliques whose cross-pairs form 4-cycles, so the whole $`m`$-cycle induces $`K_m`$.
5. **Step 3 ($`m = 5`$):** On a chordless 5-cycle, $`0 = P_{\lt}(t_0) = N_5 t_0(1 + t_0)`$ ($`N_5 \ge 1`$), contradicting $`t_0 \notin \{0, -1\}`$.
6. **Step 4 (Main Lemma, $`m \ge 6`$, $`r = m - 3 \ge 3`$):** On a chordless $`m`$-cycle with internal vertex set $`T = \{u_0, \dots, u_{r-1}\}`$, define a **single universal nested coordinate family** of $`2^r`$ linear orders whose $`2r + 1`$ candidate coordinates form an exact bijection onto $`\{0, 1, \dots, 2r\}`$ (with external vertices in $`(-\infty, 0)`$).
7. Forming $`S_r(t_0) = \sum_{\epsilon \in \{0, 1\}^r} (-1)^{|\epsilon|} P_{\lt_\epsilon}(t_0) = 0`$ cancels every $`m`$-cycle with $`T' \neq T`$ identically by flipping one bit; chordlessness leaves only $`C`$, giving $`0 = S_r(t_0) = F_r(t_0) + t_0^{r+1} F_r(t_0^{-1})`$.
8. Because the interior intervals $`[i + 2, 2r + 1 - i]`$ ($`1 \le i \le r - 2`$) are strictly nested, every interior step has the **rank-1** transfer matrix $`M_3 = \begin{pmatrix} t & -t \\ 1 & -1 \end{pmatrix}`$ satisfying $`M_3^k = (t - 1)^{k-1} M_3`$ ($`k \ge 1`$), with $`v_0 M_1 = t(t-1)(1, 0)`$ and $`w = (1 - t, 0)^{\mathsf{T}}`$.
9. Exact evaluation gives $`F_3(t) = -t(t - 1)^2`$, $`S_3(t) = -2t(t - 1)^2`$, and for all $`r \ge 4`$: $`F_r(t) = -t^2(t - 1)^{r-2}`$ and $`S_r(t) = -t(t - 1)^{r-2}\bigl(t + (-1)^r\bigr)`$.
10. The complex zero set of $`S_r(t)`$ is strictly $`\{0, 1\}`$ for even $`m \ge 6`$ and strictly $`\{0, 1, -1\}`$ for odd $`m \ge 7`$. Thus $`S_r(t_0) \neq 0`$ for every $`t_0 \in \mathbb{C} \setminus \{0, 1, -1\}`$, ruling out all chordless cycles of length $`m \ge 4`$.
11. **Step 5 (Conclusion):** Every cycle induces a clique, so every 2-connected block with at least 3 vertices is complete (every pair of vertices lies on a cycle), and every other block is $`K_1`$ or $`K_2`$. **QED**

## Verification

| Gate | Exact check | Result |
| --- | --- | --- |
| Lean 4 formalization | Standalone zero-Mathlib file `lean/YaqubiEulerianQ1.lean` with `set_option autoImplicit false`; audited for forbidden tokens and exhaustive `#print axioms` | **PASS**: 157 theorems checked, 0 warnings, 0 sorrys, 0 custom axioms, 0 `native_decide` |
| Exact Python verifier | `verify/verify_yaqubi_q1.py`: single nested family bijection onto $`\{0, \dots, 2r\}`$, rank-1 $`M_3^k = (t-1)^{k-1} M_3`$, closed forms vs $`2^r`$ sums ($`r = 3 \dots 12`$) & symbolic products ($`r = 3 \dots 50`$), zero sets & roots of unity $`i, e^{i\pi/3}, e^{2i\pi/3}`$; full raw $`\mathcal{S}(G)`$ trivariate $`\mathbb{Z}[x, y, t]`$ verification of `lem:four` and Steps 1, 3, 4 on $`C_4 \dots C_8`$, $`C_4 \sqcup K_1`$, $`K_4 - e`$, $`K_{2,3}`$, $`H_1`$ ($`n = 9`$), $`H_2`$ ($`n = 10`$); block graph positive control $`K_4 +_v K_3`$ over all 720 orders in $`\mathbb{Z}[x, y, t]`$; sharpness checks at $`t_0 \in \{0, 1, -1\}`$ (including all 5040 orders on $`C_7`$) and $`y_0 = 0`$; alternative Bézout identity ($`r = 4 \dots 30`$) & Eulerian factor check; 8 Red-Beam planted-error checks | **PASS** in ~2 seconds with pure exact integer/SymPy arithmetic |
| One-command replay | `bash verify/replay.sh` runs the Lean compile/audit and the exact Python verifier | **exit 0 iff all checks pass** |

### Scope of Lean 4 Formalization

To make the boundary between machine-checked proofs and prose/computational arguments completely explicit:

- **Formally kernel-checked in Lean 4 (`lean/YaqubiEulerianQ1.lean`, 157 theorems, zero Mathlib):**
  - Exact bijection (`nestPosVal_injective`, `nestPosVal_surjective`) and pairwise distinctness (`nestPos_and_zero_pairwise_distinct`) of the $`2r + 1`$ coordinates of the single universal nested family onto $`\{0, 1, \dots, 2r\}`$ for all $`r \ge 3`$, plus all exact edge ascent indicators along $`z \to u_0 \to \dots \to u_{r-1} \to z`$.
  - Inclusion–exclusion cancellation lemma (`altSum_cancel`) for any bit-flip-invariant summand over $`\{0, 1\}^r`$.
  - Rank-1 nested transfer-matrix identities $`M_3^2 = (t - 1) M_3`$ and $`M_3^k = (t - 1)^{k-1} M_3`$ for all $`k \ge 1`$, prefix transfer correspondence, and exact closed forms $`F_3(t) = -t(t - 1)^2`$, $`S_3(t) = -2t(t - 1)^2`$, $`F_r(t) = -t^2(t - 1)^{r-2}`$, and $`S_r(t) = -t(t - 1)^{r-2}(t + (-1)^r)`$ for all $`r \ge 4`$.
  - Universal nonvanishing over **any** field $`K`$ with $`2 \neq 0`$ (in particular $`\mathbb{C}`$, with no order axioms required): $`t \notin \{0, 1, -1\} \implies S_r(t) \neq 0`$ for all $`r \ge 3`$ (`nestS_ne_zero_all_r_field`), even-cycle nonvanishing for $`t \notin \{0, 1\}`$ (`nestS_ne_zero_odd_r_field`), and the common extraction factor $`y_0^d (t_0 - 1)^2 \neq 0`$ (`extraction_factor_ne_zero_field`).
  - The earlier `v1.0` alternating family, ordered-field nonvanishing theorems, and the exact polynomial Bézout identity (`bezout_identity_odd`, `bezout_identity_even`).
  - The graph-theoretic chord-induction clique lemma (`chord_cycle_clique`): if every 4-cycle and every shorter cycle induces a clique, then any cycle with a chord induces a clique.
- **Proved in prose and verified computationally outside Lean 4:**
  - `lean/YaqubiEulerianQ1.lean` does **not** define the set of graph-supported permutations $`\mathcal{S}(G)`$, the polynomial $`\mathcal{E}_{G,\lt}(x, y, t)`$, Lemma `lem:four` or Proposition `prop:block` from `arXiv:2612.39302v1`, or the final block-graph equivalence theorem. Those steps are proved in `PROOF.md` and independently checked directly from raw $`\mathcal{S}(G)`$ enumeration on concrete graphs in `verify/verify_yaqubi_q1.py`.

## Reproduce

```bash
bash verify/replay.sh
```

Requirements: `lean` (Lean 4) and `python3` with `sympy`.

## Repository Layout

- `PROOF.md` — complete self-contained proof for all complex $`t_0 \in \mathbb{C} \setminus \{0, 1, -1\}`$ and $`y_0 \in \mathbb{C} \setminus \{0\}`$, including the pre-Step-1 extraction lemma, sharpness remark, and historical Bézout remark.
- `lean/YaqubiEulerianQ1.lean` — standalone zero-Mathlib Lean 4 formalization of the algebraic, transfer-matrix, nonvanishing, and chord-induction pillars (157 theorems).
- `verify/verify_yaqubi_q1.py` — exact integer/SymPy verifier (single nested family, full trivariate raw $`\mathcal{S}(G)`$ enumeration, sharpness checks, Bézout identity, modular nonvanishing, 8 Red-Beam mutation checks).
- `verify/audit_lean.py` — deterministic Lean 4 audit gate (forbidden tokens, `autoImplicit`, exhaustive `#print axioms`, anti-vacuity).
- `verify/replay.sh` — one-command replay of all checks.
- `CITATION.cff` — citation metadata (CFF 1.2.0).
- `LICENSE` — MIT License, Copyright (c) 2026 Pranav Bijwe.

## Acknowledgments

We warmly thank **Daniel Yaqubi** and **Madjid Mirzavaziri** for independently verifying `v1.0` and sharing four constructive remarks that directly motivated `v2.0`: the pre-Step-1 permutation-type clarification, the general $`y_0 \neq 0`$ observation, the challenge to eliminate the non-real root-of-unity exclusion across all cycle lengths, and the explicit Lean 4 scope statement above.

## Transparent AI Disclosure

Sole human author: **Pranav Bijwe** (MIT License). This repository was developed with AI systems under his direction:

- **Gemini 4 Neon**: orchestration, the real-$`t_0`$ and all-complex-$`t_0`$ single-family nested transfer-matrix proofs, and independent skeptical verification.
- **DeepSeek**: initial exploration, Lean 4 formalization, and verification packaging.

Every mathematical claim is backed by the self-contained proof in `PROOF.md`, the machine-checked Lean 4 theorems in `lean/YaqubiEulerianQ1.lean`, and the exact verification suite in `verify/verify_yaqubi_q1.py`.
