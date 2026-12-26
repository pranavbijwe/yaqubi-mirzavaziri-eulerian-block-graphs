# Complete Proof of Yaqubi–Mirzavaziri Open Question 1 (`arXiv:2612.39302v1`) for All Complex $`t_0 \in \mathbb{C} \setminus \{0, 1, -1\}`$ and $`y_0 \in \mathbb{C} \setminus \{0\}`$

## Theorem (Complete Resolution of Open Question 1 — Strengthening of Proposition `prop:neg`)

Let $`t_0 \in \mathbb{C} \setminus \{0, 1, -1\}`$ and $`y_0 \in \mathbb{C} \setminus \{0\}`$ be **arbitrary nonzero complex numbers** with $`t_0 \neq \pm 1`$ (in particular, $`t_0`$ may be **any** complex root $`t_0 \neq -1`$ of **any** Eulerian polynomial $`A_k(t)`$, including $`t_0 = -2 \pm \sqrt{3}`$ of $`A_3`$, as well as any non-real root of unity). Then for every finite simple undirected graph $`G = (V, E)`$, the specialized Eulerian–Stirling polynomial

```math
\mathcal{E}_{G,<}(x, y_0, t_0) = \sum_{\sigma \in \mathcal{S}(G)} x^{\mathrm{cyc}(\sigma)}\, y_0^{\mathrm{fix}(\sigma)}\, t_0^{\mathrm{exc}_<(\sigma)} \in \mathbb{C}[x]
```

is independent of the linear order $`\lt`$ on $`V`$ **if and only if** every block of $`G`$ is complete.

Both parameter exclusions ($`t_0 \notin \{0, 1, -1\}`$ and $`y_0 \neq 0`$) are **sharp** (see the Sharpness Remark below).

---

## Proof

The "if" direction (every block complete implies order-independence identically in $`\mathbb{Z}[x, y, t]`$) is Proposition `prop:block` of Yaqubi and Mirzavaziri (`arXiv:2612.39302v1`).

Assume conversely that $`t_0 \in \mathbb{C} \setminus \{0, 1, -1\}`$, $`y_0 \in \mathbb{C} \setminus \{0\}`$, and $`\mathcal{E}_{G,\lt}(x, y_0, t_0)`$ is independent of the linear order $`\lt`$ on $`V`$ ($`n = |V|`$).

### Preliminaries (Coefficient Extraction from Lemma `lem:four`)

Suppose $`a - b - c`$ is an induced $`P_3`$ in $`G`$ ($`ab, bc \in E(G)`$, $`ac \notin E(G)`$), and let $`k \ge 4`$ be the length of a shortest cycle in $`G`$ containing the path $`a - b - c`$.

Fix any linear order $`\lt`$ on the contracted vertex set $`W = (V \setminus \{a, b, c\}) \cup \{z\}`$, and let $`\mathcal{E}_{abc}, \mathcal{E}_{bac}, \mathcal{E}_{cab}, \mathcal{E}_{cba}`$ denote the polynomials $`\mathcal{E}_{G,\lt_w}(x, y, t)`$ obtained by replacing $`z`$ with the consecutive triple $`w \in \{abc, bac, cab, cba\}`$. By Lemma `lem:four` of `arXiv:2612.39302v1`, the alternating combination $`\mathcal{E}_{abc} - \mathcal{E}_{bac} - \mathcal{E}_{cab} + \mathcal{E}_{cba}`$ is supported solely on permutations $`\sigma \in \mathcal{S}(G)`$ satisfying either $`(\sigma(a) = b,\; \sigma(b) = c)`$ or $`(\sigma(c) = b,\; \sigma(b) = a)`$, with common factor $`(t - 1)^2`$.

Consider any such permutation $`\sigma`$. Since $`ac \notin E(G)`$, the cycle of $`\sigma`$ containing $`a, b, c`$ must traverse an undirected cycle of $`G`$ passing through $`a - b - c`$ (in one of its two orientations), so its length $`\ell`$ satisfies $`\ell \ge k`$. The remaining $`n - \ell`$ vertices decompose into at most $`n - \ell`$ cycles, with equality if and only if every vertex outside that cycle is a fixed point. Consequently,

```math
\mathrm{cyc}(\sigma) \le 1 + (n - \ell) \le n - k + 1,
```

with equality **if and only if** $`\sigma`$ consists of a single directed $`k`$-cycle passing through $`a \to b \to c`$ or $`c \to b \to a`$ together with $`n - k`$ fixed points.

Every such extremal permutation has $`\mathrm{fix}(\sigma) = n - k`$, so it contributes the common factor $`y_0^{n - k}`$ at $`y = y_0`$. Moreover, contracting $`a - b - c`$ to $`z`$ maps the two orientations of an undirected $`k`$-cycle $`C'`$ through $`a - b - c`$ to the two opposite orientations of a directed $`(k - 2)`$-cycle $`D_{C'}`$ on $`W`$, which have $`e_{\lt}(C')`$ and $`k - 2 - e_{\lt}(C')`$ ascents under $`\lt`$, respectively (where $`e_{\lt}(C')`$ counts ascents along $`D_{C'}`$ oriented $`a \to b \to c`$). Extracting the coefficient of $`x^{n - k + 1}`$ in Lemma `lem:four` at $`(y_0, t_0)`$ therefore gives

```math
0 = y_0^{n - k}\,(t_0 - 1)^2 \sum_{\substack{C' \ni a-b-c \\ |C'| = k}} \bigl(t_0^{e_<(C')} + t_0^{k - 2 - e_<(C')}\bigr).
```

Since $`y_0 \neq 0`$ and $`t_0 \neq 1`$, order-independence of $`\mathcal{E}_{G,\lt}(x, y_0, t_0)`$ forces

```math
P_<(t_0) := \sum_{\substack{C' \ni a-b-c \\ |C'| = k}} \bigl(t_0^{e_<(C')} + t_0^{k - 2 - e_<(C')}\bigr) = 0
```

for **every** linear order $`\lt`$ on $`W`$.

We now prove by strong induction on $`m \ge 4`$ that **every cycle of length $`m`$ in $`G`$ induces a clique $`K_m`$**.

---

### Step 1 (Base Case $`m = 4`$): Every 4-cycle induces $`K_4`$

Suppose for contradiction that $`G`$ contains a 4-cycle $`(a, b, c, d)`$ that does not induce $`K_4`$. Relabeling cyclically if necessary, we may assume the diagonal $`ac \notin E(G)`$. Then $`a - b - c`$ is an induced $`P_3`$ whose shortest containing cycle has length $`k = 4`$ (no 3-cycle contains $`a - b - c`$ because $`ac \notin E(G)`$).

For every 4-cycle $`C' = (a, b, c, v)`$ through $`a - b - c`$, the contracted directed 2-cycle $`D_{C'}`$ is $`z \to v \to z`$; regardless of whether $`z \lt v`$ or $`v \lt z`$, exactly one of the two directed edges is an ascent, so $`e_{\lt}(C') = 1`$ identically and $`t_0^{e_{\lt}(C')} + t_0^{2 - e_{\lt}(C')} = 2 t_0`$. Applying the Preliminaries identity yields

```math
0 = P_<(t_0) = 2 N_4 \, t_0,
```

where $`N_4 \ge 1`$ is the number of 4-cycles containing $`a - b - c`$. Since $`t_0 \neq 0`$, this is a contradiction. Therefore every 4-cycle in $`G`$ induces $`K_4`$.

---

### Step 2 (Inductive Step $`m \ge 5`$): Cycles with chords induce cliques

Assume every cycle of length $`\ell`$ with $`4 \le \ell \lt m`$ induces a clique $`K_\ell`$, and let $`C`$ be an $`m`$-cycle. If $`C`$ has a chord $`AB`$, it splits into two shorter cycles $`C_1, C_2`$ of lengths $`p, q \ge 3`$ ($`p + q = m + 2`$, so $`p, q \lt m`$) sharing edge $`AB`$. By induction, $`V(C_1)`$ and $`V(C_2)`$ are cliques. For any $`u \in V(C_1) \setminus \{A, B\}`$ and $`v \in V(C_2) \setminus \{A, B\}`$, the vertices $`A - u - B - v - A`$ form a 4-cycle, which induces $`K_4`$ by Step 1; hence $`uv \in E(G)`$. Thus $`V(C)`$ is a clique.

---

### Step 3: No chordless cycle of length $`m = 5`$

Suppose $`C = (v_1, v_2, v_3, v_4, v_5)`$ is a chordless 5-cycle. Set $`a = v_1`$, $`b = v_2`$, $`c = v_3`$ (an induced $`P_3`$). Any cycle through $`a - b - c`$ has length at least 4 (as $`ac \notin E`$), and cannot have length 4 by Step 1 (which would force $`ac \in E`$). Thus the shortest cycle length through $`a - b - c`$ is $`k = 5`$.

For every 5-cycle $`C'`$ through $`a - b - c`$, the contracted directed 3-cycle $`D_{C'}`$ has $`e_{\lt}(C') \in \{1, 2\}`$, so in every case

```math
t_0^{e_<(C')} + t_0^{3 - e_<(C')} = t_0 + t_0^2 = t_0(1 + t_0).
```

Hence the Preliminaries identity gives $`0 = P_{\lt}(t_0) = N_5 \, t_0(1 + t_0)`$, where $`N_5 \ge 1`$ is the number of 5-cycles through $`a - b - c`$. Since $`t_0 \notin \{0, -1\}`$, this is a contradiction.

---

### Step 4 (Main Lemma): No chordless cycle of length $`m \ge 6`$ for any complex $`t_0 \notin \{0, 1, -1\}`$

Suppose $`C = (a, b, c, u_0, u_1, \dots, u_{r-1})`$ is a chordless $`m`$-cycle with $`m \ge 6`$, where $`r = m - 3 \ge 3`$ and $`T = \{u_0, u_1, \dots, u_{r-1}\}`$. By the induction hypothesis, no cycle of length strictly less than $`m`$ passes through $`a - b - c`$ (otherwise its vertices would induce a clique, forcing $`ac \in E`$). Hence the Preliminaries identity gives $`P_{\lt}(t_0) = 0`$ for every linear order $`\lt`$ on $`W = (V \setminus \{a, b, c\}) \cup \{z\}`$.

#### Single Universal Nested Coordinate Family

Place all external vertices $`W \setminus (T \cup \{z\})`$ at arbitrary fixed distinct negative coordinates in $`(-\infty, 0)`$, and define a family of $`2^r`$ linear orders $`\{\lt_\epsilon : \epsilon \in \{0, 1\}^r\}`$ on $`W`$ by setting $`\mathrm{pos}(z) = 0`$ and, for each $`\epsilon = (\epsilon_0, \dots, \epsilon_{r-1}) \in \{0, 1\}^r`$,

```math
\mathrm{pos}_\epsilon(u_0) =
\begin{cases}
2 & \epsilon_0 = 0, \\
r + 1 & \epsilon_0 = 1,
\end{cases}
```

```math
\mathrm{pos}_\epsilon(u_i) =
\begin{cases}
i + 2 & \epsilon_i = 0, \\
2r + 1 - i & \epsilon_i = 1,
\end{cases}
\qquad (1 \le i \le r - 2),
```

```math
\mathrm{pos}_\epsilon(u_{r-1}) =
\begin{cases}
1 & \epsilon_{r-1} = 0, \\
r + 2 & \epsilon_{r-1} = 1.
\end{cases}
```

**Bijection onto $`\{0, 1, \dots, 2r\}`$ and pairwise distinctness.** For every $`r \ge 3`$, the $`2r + 1`$ assigned candidate coordinates partition $`\{0, 1, \dots, 2r\}`$ with zero collisions:

- $`\{0\}`$: $`\mathrm{pos}(z)`$;
- $`\{1\}`$: $`\mathrm{pos}_0(u_{r-1})`$;
- $`\{2\}`$: $`\mathrm{pos}_0(u_0)`$;
- $`\{3, 4, \dots, r\}`$: $`\{\mathrm{pos}_0(u_i) : 1 \le i \le r - 2\}`$;
- $`\{r + 1\}`$: $`\mathrm{pos}_1(u_0)`$;
- $`\{r + 2\}`$: $`\mathrm{pos}_1(u_{r-1})`$;
- $`\{r + 3, r + 4, \dots, 2r\}`$: $`\{\mathrm{pos}_1(u_i) : 1 \le i \le r - 2\}`$.

Since every vertex of $`W \setminus (T \cup \{z\})`$ sits at a distinct negative coordinate in $`(-\infty, 0)`$, all $`|W|`$ coordinates are pairwise distinct for every $`\epsilon \in \{0, 1\}^r`$.

Now form the inclusion–exclusion alternating sum

```math
S_r(t_0) := \sum_{\epsilon \in \{0, 1\}^r} (-1)^{|\epsilon|}\, P_{<_\epsilon}(t_0) = 0, \qquad |\epsilon| := \sum_{i=0}^{r-1} \epsilon_i.
```

**Cancellation of all other $`m`$-cycles ($`T' \neq T`$).** Let $`C'`$ be any $`m`$-cycle through $`a - b - c`$ with internal vertex set $`T' = V(C') \setminus \{a, b, c\}`$ of size $`r`$. If $`T' \neq T`$, pick any index $`j \in \{0, \dots, r - 1\}`$ with $`u_j \notin T'`$. Flipping $`\epsilon_j \mapsto 1 - \epsilon_j`$ moves only $`u_j`$ and leaves every coordinate of $`\{z\} \cup T'`$ completely unchanged; hence $`e_{\lt_\epsilon}(C') = e_{\lt_{\epsilon \oplus e_j}}(C')`$, while $`(-1)^{|\epsilon|} + (-1)^{|\epsilon \oplus e_j|} = 0`$. Pairing $`\epsilon`$ with $`\epsilon \oplus e_j`$ cancels $`C'`$ identically.

**Uniqueness on $`T`$.** Because $`C`$ is chordless, the induced subgraph on $`\{a, b, c\} \cup T`$ is precisely the cycle $`C`$ itself; hence $`C`$ is the unique undirected $`m`$-cycle through $`a - b - c`$ with internal vertex set $`T`$. Therefore

```math
0 = S_r(t_0) = F_r(t_0) + t_0^{r+1} F_r(t_0^{-1}), \qquad F_r(t) := \sum_{\epsilon \in \{0, 1\}^r} (-1)^{|\epsilon|}\, t^{e_{<_\epsilon}(C)}.
```

#### Exact Rank-1 Transfer-Matrix Evaluation of $`F_r(t)`$ and $`S_r(t)`$

Along the directed $`(r + 1)`$-cycle $`D_C : z \to u_0 \to u_1 \to \dots \to u_{r-1} \to z`$, the ascent indicator of each edge depends only on the $`\epsilon`$-bits of its two endpoints:

1. **Edge $`z \to u_0`$.** Since $`0 \lt 2 \lt r + 1`$, $`z \to u_0`$ is always an ascent; including $`(-1)^{\epsilon_0}`$, the initial row vector is

```math
v_0 = \begin{pmatrix} t & -t \end{pmatrix}.
```

2. **Edge $`u_0 \to u_1`$.** For every $`r \ge 3`$, $`2 \lt 3 \lt r + 1 \lt 2r`$, so $`\mathrm{pos}_\epsilon(u_0) \lt \mathrm{pos}_\epsilon(u_1)`$ fails only at $`(\epsilon_0, \epsilon_1) = (1, 0)`$. Including $`(-1)^{\epsilon_1}`$, the first transition matrix is

```math
M_1 = \begin{pmatrix} t & -t \\ 1 & -t \end{pmatrix}, \qquad v_0 M_1 = \begin{pmatrix} t^2 - t & 0 \end{pmatrix} = t(t - 1)\begin{pmatrix} 1 & 0 \end{pmatrix}.
```

3. **Nested interior edges $`u_i \to u_{i+1}`$ for $`1 \le i \le r - 3`$.** Since $`1 \le i \le r - 3`$, the two-point intervals are strictly nested:

```math
i + 2 < i + 3 \le r < r + 3 \le 2r - i < 2r + 1 - i.
```

Hence $`\mathrm{pos}_\epsilon(u_i) \lt \mathrm{pos}_\epsilon(u_{i+1})`$ holds **if and only if** $`\epsilon_i = 0`$, independent of $`\epsilon_{i+1}`$. Including $`(-1)^{\epsilon_{i+1}}`$, every interior step has the **rank-1** transfer matrix

```math
M_3 = \begin{pmatrix} t & -t \\ 1 & -1 \end{pmatrix} = \begin{pmatrix} t \\ 1 \end{pmatrix}\begin{pmatrix} 1 & -1 \end{pmatrix}.
```

Since $`\begin{pmatrix} 1 & -1 \end{pmatrix}\begin{pmatrix} t \\ 1 \end{pmatrix} = t - 1`$, direct multiplication gives $`M_3^2 = (t - 1) M_3`$ and by induction

```math
M_3^k = (t - 1)^{k - 1} M_3 = (t - 1)^{k - 1} \begin{pmatrix} t \\ 1 \end{pmatrix}\begin{pmatrix} 1 & -1 \end{pmatrix} \qquad \text{for every } k \ge 1.
```

4. **Final two edges $`u_{r-2} \to u_{r-1} \to z`$.** For every $`r \ge 3`$, $`0 \lt 1 \lt r \lt r + 2 \lt r + 3`$. Thus $`u_{r-1} \to z`$ is always a descent (weight $`1`$). From $`\epsilon_{r-2} = 0`$ (coordinate $`r`$), $`\epsilon_{r-1} = 0`$ ($`1 \lt r`$) gives $`+1`$ and $`\epsilon_{r-1} = 1`$ ($`r + 2 > r`$) gives $`-t`$, total $`1 - t`$; from $`\epsilon_{r-2} = 1`$ (coordinate $`r + 3`$), both $`1 \lt r + 3`$ and $`r + 2 \lt r + 3`$ are descents, total $`1 - 1 = 0`$. Thus the terminal column vector is

```math
w = \begin{pmatrix} 1 - t \\ 0 \end{pmatrix}.
```

Therefore $`F_r(t) = v_0 M_1 M_3^{r - 3} w`$:

- **For $`r = 3`$ ($`m = 6`$):** $`M_3^0 = I_2`$, so

```math
F_3(t) = t(t - 1)\begin{pmatrix} 1 & 0 \end{pmatrix}\begin{pmatrix} 1 - t \\ 0 \end{pmatrix} = -t(t - 1)^2,
```

```math
S_3(t) = -t(t - 1)^2 - t^4 \cdot t^{-1}(t^{-1} - 1)^2 = -2t(t - 1)^2.
```

- **For all $`r \ge 4`$ ($`m \ge 7`$):** $`r - 3 \ge 1`$, so

```math
F_r(t) = t(t - 1)\begin{pmatrix} 1 & 0 \end{pmatrix}\cdot (t - 1)^{r - 4}\begin{pmatrix} t \\ 1 \end{pmatrix}\begin{pmatrix} 1 & -1 \end{pmatrix}\begin{pmatrix} 1 - t \\ 0 \end{pmatrix} = -t^2(t - 1)^{r - 2},
```

```math
S_r(t) = -t^2(t - 1)^{r - 2} - t^{r + 1}\, t^{-2}(t^{-1} - 1)^{r - 2} = -t(t - 1)^{r - 2}\bigl(t + (-1)^r\bigr).
```

**Zero set over $`\mathbb{C}`$.**

- For **even** $`m \ge 6`$ (odd $`r = m - 3 \ge 3`$): $`S_3(t) = -2t(t - 1)^2`$ and $`S_r(t) = -t(t - 1)^{r - 1}`$ ($`r \ge 5`$ odd), whose complex zero set is **strictly $`\{0, 1\}`$** (not even $`-1`$!).
- For **odd** $`m \ge 7`$ (even $`r = m - 3 \ge 4`$): $`S_r(t) = -t(t - 1)^{r - 2}(t + 1)`$, whose complex zero set is **strictly $`\{0, 1, -1\}`$**.

Hence for every $`t_0 \in \mathbb{C} \setminus \{0, 1, -1\}`$ and every $`r \ge 3`$, $`S_r(t_0) \neq 0`$, contradicting $`S_r(t_0) = 0`$. Thus $`G`$ contains no chordless cycle of any length $`m \ge 4`$.

---

### Step 5: Conclusion

By Steps 1–4, every cycle in $`G`$ induces a clique. In any 2-connected block $`B`$ of $`G`$ with $`|V(B)| \ge 3`$, every pair of distinct vertices lies on a common cycle and is therefore adjacent; thus $`B`$ is complete. Every remaining block is $`K_1`$ or $`K_2`$, also complete. Therefore every block of $`G`$ is complete. $`\blacksquare`$

---

## Remarks

### Sharpness of $`t_0 \notin \{0, 1, -1\}`$ and $`y_0 \neq 0`$

1. **$`t_0 \in \{0, 1\}`$:** On any finite linear order, every cycle of length at least $`2`$ contains an ascent (starting from its minimum vertex), so only the identity permutation has zero ascents; hence $`\mathcal{E}_{G,\lt}(x, y_0, 0) = x^n y_0^n`$ is order-independent for every graph $`G`$. Likewise $`\mathcal{E}_{G,\lt}(x, y_0, 1) = \sum_{\sigma \in \mathcal{S}(G)} x^{\mathrm{cyc}(\sigma)} y_0^{\mathrm{fix}(\sigma)}`$ is trivially independent of $`\lt`$.
2. **$`t_0 = -1`$:** **Every odd cycle $`C_{2k+1}`$ ($`k \ge 2`$)** is a non-block graph for which $`\mathcal{E}_{C_{2k+1},\lt}(x, y, -1)`$ is identically independent of $`\lt`$ for all $`x, y`$. Indeed, every $`\sigma \in \mathcal{S}(C_{2k+1})`$ decomposes either into fixed points ($`t^0 = 1`$) and disjoint edge $`2`$-cycles (each having exactly $`1`$ ascent regardless of $`\lt`$, contributing $`t^1 = -1`$), or into the spanning $`(2k+1)`$-cycle in one of its two orientations, whose contributions $`(-1)^e`$ and $`(-1)^{2k+1-e} = -(-1)^e`$ cancel identically.
3. **$`y_0 = 0`$:** Setting $`y_0 = 0`$ restricts the sum to derangements ($`\mathrm{fix}(\sigma) = 0`$). For any non-block graph having no derangements — for example $`G = C_4 \sqcup K_1`$, or even the **connected** non-block graph obtained by attaching a single pendant edge to $`C_4`$ (any derangement must pair the pendant leaf with its neighbor on $`C_4`$, leaving a $`P_3`$ with no derangement) — we have $`\mathcal{E}_{G,\lt}(x, 0, t_0) \equiv 0`$, which is order-independent for all $`x, t_0`$.

### Historical / Alternative Proof Remark (Bézout Identity)

In an earlier version (`v1.0`), Step 4 used an alternating coordinate family whose transfer matrix $`M = \begin{pmatrix} t & -t \\ 1 & -t \end{pmatrix}`$ satisfied $`M^2 = t(t - 1) I_2`$, giving $`S_{2q+1}^{(1)}(t) = -t(t - 1)^{q+1}(t^{q-1} + (-1)^{q+1})`$ and $`S_{2q}^{(1)}(t) = t(t - 1)^q(t^{q-1} + (-1)^q)`$. That single family ruled out all real $`t_0 \notin \{0, 1, -1\}`$ but vanished at non-real roots of unity when $`r \ge 6`$. It can also be extended to all complex $`t_0 \in \mathbb{C} \setminus \{0, 1, -1\}`$ by pairing it with a single boundary-shifted family $`S_r^{(2)}(t)`$ ($`r \ge 4`$) via the exact Bézout identity in $`\mathbb{Z}[t]`$:

```math
(t - 1)\, S_r^{(1)}(t) + t\, S_r^{(2)}(t) = (-1)^{\lfloor r/2 \rfloor}\, t\, (t - 1)^{\lfloor (r + 3)/2 \rfloor}\, (t + 1).
```

The single universal nested coordinate family in Step 4 above achieves the same full complex result in one family with a rank-1 transfer matrix.

---

## Acknowledgments

We warmly thank **Daniel Yaqubi** and **Madjid Mirzavaziri** for their thorough independent review of `v1.0` and for four constructive remarks that directly led to this upgraded `v2.0` proof: (1) adding the explicit pre-Step-1 permutation-type bridge lemma for extracting the $`x^{n-k+1}`$ coefficient from Lemma `lem:four`; (2) highlighting the general $`y_0 \neq 0`$ specialization and the common $`y_0^{n-k}`$ factor; (3) posing the challenge of eliminating the non-real root-of-unity exclusion for all cycle lengths $`m`$; and (4) documenting the exact scope of the Lean 4 formalization.
