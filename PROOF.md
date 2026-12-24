# Complete Proof of Yaqubi–Mirzavaziri Open Question 1 (`arXiv:2612.39302v1`) for All Real $`t_0 \notin \{0, 1, -1\}`$

## Theorem (Complete Resolution of Open Question 1 — Strengthening of Proposition `prop:neg`)

Let $`t_0 \in \mathbb{R} \setminus \{0, 1, -1\}`$ be **any** real number different from $0, 1, -1$ (in particular, $`t_0`$ may be **any** real zero $`t_0 \neq -1`$ of **any** Eulerian polynomial $`A_k(t)`$, including $`t_0 = -2 \pm \sqrt{3}`$ of $`A_3`$). Then for every finite simple undirected graph $`G = (V, E)`$, the specialized Eulerian–Stirling polynomial $`\mathcal{E}_{G,<}(x, 1, t_0)`$ is independent of the linear order $<$ on $V$ **if and only if** every block of $G$ is complete.

*(In fact, the proof establishes the same equivalence for every complex number $`t_0 \in \mathbb{C} \setminus \{0, 1, -1\}`$ that is not a root of unity, and for every real $`t_0 \notin \{0, 1, -1\}`$ unconditionally.)*

---

## Proof

The "if" direction (every block complete implies order-independence for all $t$) is Proposition `prop:block` of Yaqubi and Mirzavaziri (`arXiv:2612.39302v1`).

Assume conversely that $`t_0 \in \mathbb{R} \setminus \{0, 1, -1\}`$ and that $`\mathcal{E}_{G,<}(x, 1, t_0)`$ is independent of the linear order $<$ on $V$ ($`n = |V|`$). We prove by strong induction on $m \ge 4$ that **every cycle of length $m$ in $G$ induces a clique $`K_m`$**.

### Step 1 (Base Case $m = 4$): Every 4-cycle induces $`K_4`$

Suppose for contradiction that $G$ contains a 4-cycle $`(a, b, c, d)`$ that does not induce $`K_4`$. Relabeling cyclically if necessary, we may assume the diagonal $`ac \notin E(G)`$. Then $a - b - c$ is an induced path of length $2$ ($`ab, bc \in E`$, $`ac \notin E`$). No 3-cycle contains $a - b - c$ (since $`ac \notin E`$), while $`(a, b, c, d)`$ is a 4-cycle containing $a - b - c$; hence the shortest cycle containing $a - b - c$ has length $k = 4$.

Fix any linear order $<$ on $`W = (V \setminus \{a, b, c\}) \cup \{z\}`$. By Lemma `lem:four` of `arXiv:2612.39302v1`, order-independence of $`\mathcal{E}_{G,<}(x, 1, t_0)`$ forces the coefficient of $`x^{n - 3}`$ in $`\mathcal{E}_{abc} - \mathcal{E}_{bac} - \mathcal{E}_{cab} + \mathcal{E}_{cba}`$ at $t = t_0$ to vanish:

```math
0 = (t_0 - 1)^2 \sum_{\substack{C' \ni a-b-c \\ |C'| = 4}} \bigl(t_0^{e_<(C')} + t_0^{4 - 2 - e_<(C')}\bigr),
```

where $`e_<(C')`$ is the number of ascents along the directed 2-cycle $`D_{C'}`$ obtained from $`C'`$ by contracting $a - b - c$ to $z$. For every 4-cycle $`C' = (a, b, c, y)`$ containing $a - b - c$, $`D_{C'}`$ is simply $z \to y \to z$; regardless of whether $z < y$ or $y < z$, exactly one of the two directed edges is an ascent, so $`e_<(C') = 1`$ identically and $`t_0^{e_<(C')} + t_0^{2 - e_<(C')} = 2 t_0`$.

Consequently,

```math
0 = 2 N_4 \, t_0 (t_0 - 1)^2,
```

where $`N_4 \ge 1`$ is the number of 4-cycles containing $a - b - c$. Since $`t_0 \notin \{0, 1\}`$, this is a contradiction. Therefore every 4-cycle in $G$ induces $`K_4`$.

### Step 2 (Inductive Step $m \ge 5$): Cycles with chords induce cliques

Assume every cycle of length $`\ell`$ with $4 \le \ell < m$ induces a clique $`K_\ell`$, and let $C$ be an $m$-cycle. If $C$ has a chord $AB$, it splits into two shorter cycles $`C_1, C_2`$ of lengths $p, q \ge 3$ ($`p + q = m + 2`$, so $p, q < m$) sharing edge $AB$. By induction, $`V(C_1)`$ and $`V(C_2)`$ are cliques. For any $`x \in V(C_1) \setminus \{A, B\}`$ and $`y \in V(C_2) \setminus \{A, B\}`$, the vertices $A - x - B - y - A$ form a 4-cycle, which induces $`K_4`$ by Step 1; hence $xy \in E(G)$. Thus $V(C)$ is a clique.

### Step 3: No chordless cycle of length $m = 5$

Suppose $`C = (v_1, v_2, v_3, v_4, v_5)`$ is a chordless 5-cycle. Set $a = v_1$, $b = v_2$, $c = v_3$ (an induced $`P_3`$). Any cycle through $a - b - c$ has length at least $4$ (as $`ac \notin E`$); it cannot have length $4$ by Step 1 (which would force $`ac \in E`$). Thus the shortest cycle length through $a - b - c$ is $m = 5$.

By Lemma `lem:four` of `arXiv:2612.39302v1`, for every linear order $<$ on $`W = (V \setminus \{a, b, c\}) \cup \{z\}`$, order-independence forces the $`x^{n-m+1}`$ coefficient of $`\mathcal{E}_{abc} - \mathcal{E}_{bac} - \mathcal{E}_{cab} + \mathcal{E}_{cba}`$ to vanish. Since $`(t_0 - 1)^2 \neq 0`$, this yields

```math
P_<(t_0) := \sum_{\substack{C' \ni a-b-c \\ |C'| = m}} \bigl(t_0^{e_<(C')} + t_0^{m - 2 - e_<(C')}\bigr) = 0
```

for every linear order $<$ on $W$, where $`e_<(C')`$ is the number of ascents along the directed $`(m-2)`$-cycle $`D_{C'}`$ obtained from $`C'`$ by contracting $a - b - c$ to $z$ (oriented $a \to b \to c$).

For $m = 5$, every 5-cycle $`C'`$ through $a - b - c$ has $`m - 2 = 3`$ edges in $`D_{C'}`$, so $`e_<(C') \in \{1, 2\}`$ and in **every** case

```math
t_0^{e_<(C')} + t_0^{3 - e_<(C')} = t_0 + t_0^2 = t_0(1 + t_0).
```

Thus $`P_<(t_0) = N_5 \cdot t_0(1 + t_0)`$, where $`N_5 \ge 1`$ is the number of 5-cycles through $a - b - c$. Since $`t_0 \notin \{0, -1\}`$, $`P_<(t_0) \neq 0`$, contradiction.

### Step 4 (Main Lemma): No chordless cycle of length $m \ge 6$ for any real $`t_0 \notin \{0, 1, -1\}`$

Suppose $`C = (a, b, c, u_0, u_1, \dots, u_{r-1})`$ is a chordless $m$-cycle with $m \ge 6$, where $r = m - 3 \ge 3$ and $`T = \{u_0, u_1, \dots, u_{r-1}\}`$. By the induction hypothesis, no cycle of length less than $m$ passes through $a - b - c$ (otherwise its vertices would form a clique containing $ac \notin E$). Hence Lemma `lem:four` again yields $`P_<(t_0) = 0`$ for every linear order $<$ on $`W = (V \setminus \{a, b, c\}) \cup \{z\}`$.

Define a family of $`2^r`$ linear orders $`\{<_\epsilon : \epsilon \in \{0, 1\}^r\}`$ on $W$ by assigning real coordinates to all vertices of $W$ as follows. Place all vertices of $`W \setminus (T \cup \{z\})`$ at arbitrary fixed distinct positions strictly less than $-10$, and place $z$ at coordinate $0$. For each $`\epsilon = (\epsilon_0, \dots, \epsilon_{r-1}) \in \{0, 1\}^r`$, assign coordinates to $`u_0, \dots, u_{r-1}`$ by:

```math
\mathrm{pos}_\epsilon(u_0) =
\begin{cases}
-1 & \epsilon_0 = 0, \\
4 & \epsilon_0 = 1,
\end{cases}
```

```math
\mathrm{pos}_\epsilon(u_i) =
\begin{cases}
2i + 1 & \epsilon_i = 0, \\
2i + 4 & \epsilon_i = 1,
\end{cases}
\qquad 1 \le i \le r - 2,
```

```math
\mathrm{pos}_\epsilon(u_{r-1}) =
\begin{cases}
2r - 1 & \epsilon_{r-1} = 0, \\
-2 & \epsilon_{r-1} = 1.
\end{cases}
```

**Distinctness of coordinates.** For every $r \ge 3$ and every $`\epsilon \in \{0, 1\}^r`$, all $`|W|`$ coordinates are pairwise distinct:

- $`W \setminus (T \cup \{z\})`$ lies in $`(-\infty, -10)`$;
- negative coordinates from $T$ lie in $`\{-2, -1\}`$ (assigned to $`u_{r-1}`$ and $`u_0`$ respectively);
- $z$ sits at $0$;
- odd positive coordinates from $T$ are $`\{2i + 1 : 1 \le i \le r - 2\} \cup \{2r - 1\} = \{3, 5, \dots, 2r - 1\}`$ (one per vertex $`u_1, \dots, u_{r-1}`$);
- even positive coordinates from $T$ are $`\{4\} \cup \{2i + 4 : 1 \le i \le r - 2\} = \{4, 6, \dots, 2r\}`$ (one per vertex $`u_0, \dots, u_{r-2}`$).

Now form the inclusion–exclusion alternating sum

```math
S_r(t_0) := \sum_{\epsilon \in \{0, 1\}^r} (-1)^{|\epsilon|}\,P_{<_\epsilon}(t_0) = 0, \qquad |\epsilon| := \sum_{i=0}^{r-1} \epsilon_i.
```

**Cancellation of all other $m$-cycles ($`T' \neq T`$).** Let $`C'`$ be any $m$-cycle through $a - b - c$ with internal vertex set $`T' = V(C') \setminus \{a, b, c\}`$ of size $r$. If $`T' \neq T`$, choose any index $`j \in \{0, \dots, r - 1\}`$ with $`u_j \notin T'`$. Flipping $`\epsilon_j \mapsto 1 - \epsilon_j`$ changes only $`\mathrm{pos}_\epsilon(u_j)`$ and leaves every coordinate of $`\{z\} \cup T'`$ completely unchanged; hence $`e_{<_\epsilon}(C') = e_{<_{\epsilon \oplus e_j}}(C')`$, while $(-1)^{|\epsilon|} + (-1)^{|\epsilon \oplus e_j|} = 0$. Pairing $`\epsilon`$ with $`\epsilon \oplus e_j`$ cancels $`C'`$ identically.

**Uniqueness on $T$.** Since $C$ is chordless, the induced subgraph on $`\{a, b, c\} \cup T`$ is precisely the cycle $C$ itself; hence $C$ is the unique undirected $m$-cycle through $a - b - c$ with internal vertex set $T$. Therefore:

```math
0 = S_r(t_0) = F_r(t_0) + t_0^{r+1} F_r(t_0^{-1}), \qquad \text{where } F_r(t) := \sum_{\epsilon \in \{0, 1\}^r} (-1)^{|\epsilon|}\,t^{e_{<_\epsilon}(C)}.
```

**Exact $2 \times 2$ transfer-matrix evaluation of $`F_r(t)`$.** Along the directed $`(r + 1)`$-cycle $`D_C : z \to u_0 \to u_1 \to \dots \to u_{r-1} \to z`$, the ascent indicator of each edge depends only on the $`\epsilon`$-bits of its two endpoints:

1. **Edge $z \to u_0$.** Here $`\mathrm{pos}_\epsilon(z) = 0`$ and $`\mathrm{pos}_\epsilon(u_0) \in \{-1, 4\}`$, so the initial row vector $`v_0 \in \mathbb{Z}[t]^{1 \times 2}`$ (including $(-1)^{\epsilon_0}$) is

```math
v_0 = \begin{pmatrix} 1 & -t \end{pmatrix}.
```

2. **Edges $u_i \to u_{i+1}$ for $0 \le i \le r - 3$.** For $i = 0$, $`\mathrm{pos}_\epsilon(u_0) \in \{-1, 4\}`$ and $`\mathrm{pos}_\epsilon(u_1) \in \{3, 6\}`$. Thus $`\mathrm{pos}(u_0) < \mathrm{pos}(u_1)`$ for $`(\epsilon_0, \epsilon_1) \in \{(0,0), (0,1), (1,1)\}`$, and $`\mathrm{pos}(u_0) > \mathrm{pos}(u_1)`$ only for $(\epsilon_0, \epsilon_1) = (1, 0)$ (since $4 > 3$). For $1 \le i \le r - 3$, $`\mathrm{pos}_\epsilon(u_i) \in \{2i+1, 2i+4\}`$ and $`\mathrm{pos}_\epsilon(u_{i+1}) \in \{2i+3, 2i+6\}`$. Again $`\mathrm{pos}(u_i) < \mathrm{pos}(u_{i+1})`$ for $`(\epsilon_i, \epsilon_{i+1}) \in \{(0,0), (0,1), (1,1)\}`$, and $`\mathrm{pos}(u_i) > \mathrm{pos}(u_{i+1})`$ only for $(\epsilon_i, \epsilon_{i+1}) = (1, 0)$ (since $2i + 4 > 2i + 3$). Including the factor $(-1)^{\epsilon_{i+1}}$, every step $i = 0, \dots, r - 3$ has the same transfer matrix

```math
M = \begin{pmatrix} t & -t \\ 1 & -t \end{pmatrix}.
```

3. **Final two edges $u_{r-2} \to u_{r-1} \to z$.** Here $`\mathrm{pos}(u_{r-2}) \in \{2r - 3, 2r\}`$ and $`\mathrm{pos}(u_{r-1}) \in \{2r - 1, -2\}`$ (with $z$ at $0$). Including $(-1)^{\epsilon_{r-1}}$: from $\epsilon_{r-2} = 0$ ($2r - 3$), $\epsilon_{r-1} = 0$ ($2r - 1 > 2r - 3$ and $2r - 1 > 0$) gives $+t$, while $\epsilon_{r-1} = 1$ ($-2 < 2r - 3$ and $-2 < 0$) gives $-t$, total $t - t = 0$; from $\epsilon_{r-2} = 1$ ($2r$), $\epsilon_{r-1} = 0$ ($2r - 1 < 2r$ and $2r - 1 > 0$) gives $+1$, while $\epsilon_{r-1} = 1$ ($-2 < 2r$ and $-2 < 0$) gives $-t$, total $1 - t$. Hence the terminal column vector is

```math
w = \begin{pmatrix} 0 \\ 1 - t \end{pmatrix}.
```

Therefore $F_r(t) = v_0 M^{r - 2} w$. Direct multiplication yields the identity

```math
M^2 = \begin{pmatrix} t^2 - t & 0 \\ 0 & t^2 - t \end{pmatrix} = t(t - 1)\,I_2.
```

Moreover $v_0 w = t(t - 1)$ and

```math
v_0 M w = \begin{pmatrix} 0 & t(t - 1) \end{pmatrix} \begin{pmatrix} 0 \\ 1 - t \end{pmatrix} = -t(t - 1)^2.
```

Consequently:

- **Odd $r = 2q + 1$ ($q \ge 1$, i.e. even $m = 2q + 4 \ge 6$):**

```math
F_{2q+1}(t) = \bigl(t(t-1)\bigr)^{q-1} (v_0 M w) = -t^q (t - 1)^{q+1},
```

```math
S_{2q+1}(t) = -t^q (t - 1)^{q+1} - t^{2q+2}\,t^{-q}(t^{-1} - 1)^{q+1} = -t (t - 1)^{q+1}\bigl(t^{q-1} + (-1)^{q+1}\bigr).
```

- **Even $r = 2q$ ($q \ge 2$, i.e. odd $m = 2q + 3 \ge 7$):**

```math
F_{2q}(t) = \bigl(t(t-1)\bigr)^{q-1} (v_0 w) = t^q (t - 1)^q,
```

```math
S_{2q}(t) = t^q (t - 1)^q + t^{2q+1}\,t^{-q}(t^{-1} - 1)^q = t (t - 1)^q \bigl(t^{q-1} + (-1)^q\bigr).
```

**Nonvanishing for every $`t_0 \in \mathbb{R} \setminus \{0, 1, -1\}`$.** For $`t_0 \in \mathbb{R} \setminus \{0, 1, -1\}`$, both $`t_0 \neq 0`$ and $`t_0 - 1 \neq 0`$.

- In $`S_{2q+1}(t_0)`$: if $q$ is odd, then $q - 1 \ge 0$ is even and $(-1)^{q+1} = +1$, so $`t_0^{q-1} + 1 \ge 1 > 0`$; if $q$ is even, then $q - 1 \ge 1$ is odd and $(-1)^{q+1} = -1$, so $`t_0^{q-1} - 1 = 0`$ if and only if $`t_0 = 1`$, which is impossible.
- In $`S_{2q}(t_0)`$: if $q$ is even, then $q - 1 \ge 1$ is odd and $(-1)^q = +1$, so $`t_0^{q-1} + 1 = 0`$ if and only if $`t_0 = -1`$, which is impossible; if $q$ is odd, then $q - 1 \ge 2$ is even and $(-1)^q = -1$, so $`t_0^{q-1} - 1 = 0`$ if and only if $`t_0 \in \{1, -1\}`$, which is impossible.

In every case $`S_r(t_0) \neq 0`$, contradicting $`S_r(t_0) = 0`$. Thus $G$ contains no chordless cycle of any length $m \ge 4$.

### Step 5: Conclusion

By Steps 1–4, every cycle in $G$ induces a clique. In any 2-connected block $B$ of $G$ with $|V(B)| \ge 3$, every pair of distinct vertices lies on a common cycle, hence is adjacent; thus $B$ is complete. Every other block is $`K_1`$ or $`K_2`$, also complete. Therefore every block of $G$ is complete. $\blacksquare$
