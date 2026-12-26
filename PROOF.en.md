# Mixed-level detecting arrays attaining the row bound on rectangular grids

**English** · [中文证明](证明.md) · [Examples and verification](README.en.md)

Let $G=P_m\square P_n$ with $m,n\ge 2$. Its vertices are pairs $(i,j)$ with $0\le i<m$ and $0\le j<n$. Two vertices are adjacent exactly when their Manhattan distance is one. A vertex is black if $i+j$ is even and white otherwise. Write each edge as $bw$, with the black endpoint first. A vertex $z$ has $v_z$ levels. Set

$$
W=\max_{bw\in E}v_bv_w,\qquad \lambda=d+1,\qquad 1\le d<\min_z v_z.
$$

Each of the following constructions gives an optimal detecting array with $N=\lambda W$ rows. A and B give base arrays. C lets individual vertices have different numbers of levels. Choose a nonconstant final level vector for a mixed-level instance.

| Theorem | Grid and level counts | Fault budget |
|---|---|---|
| A | Any rectangle. Prime powers $p\ge4\lceil m/4\rceil$ and $q\ge2n$ suffice for black and white vertices. The actual label counts may allow smaller fields. | $1\le d<\min(p,q)$ |
| B | Odd prime $h$, $m\le4h$, $n\le2h$, prime powers $p,q\ge4$. Use $ph$ and $qh$ levels. All columns remain distinct under independent level permutations. | $1\le d<\min(p,q,h)$ |
| C | Starting from $P,Q$ levels, choose any positive multiple of the corresponding count at each vertex. Equation (5) also permits unequal group sizes. | Same as the base array |

For example, let $L=2^s$ with $s\ge2$. On an $L\times L$ grid with alternating counts $L$ and $2L$, every $1\le d\le L-1$ admits

$$
\operatorname{MDAN}(d,G,\mathbf v)=2(d+1)L^2.
$$

This grid contains $(L-1)^2$ unit squares. Every edge attains the maximum product. Taking $m=2^a$, $n=2^b$, $p=2^a$ and $q=2^{b+1}$ for independent integers $a,b\ge2$ gives rectangles whose dimensions grow independently. Section 2.3 compares the number of edges in the square family with a counting bound.

## 1. Detection, the lower bound and a layer criterion

A valid interaction $T=(bw,a,c)$ specifies an edge and the levels at its endpoints. Different edges define different interactions even when the values coincide. Let $\mathcal I$ denote all valid interactions, $\rho(T)$ the set of rows covering $T$ and $\rho(F)=\bigcup_{U\in F}\rho(U)$. We require

$$
\forall F\subseteq\mathcal I,\ |F|\le d,\quad
\forall T\in\mathcal I,\qquad
\rho(T)\subseteq\rho(F)\ \Longleftrightarrow\ T\in F. \tag{1}
$$

[Definition 2.1](https://www.aimspress.com/aimspress-data/era/2025/11/PDF/era-33-11-292.pdf#page=5) specifies exactly $d$ faults. If a smaller fault set covers every row of some $T\notin F$, we can enlarge it to size $d$ while avoiding $T$, since $|\mathcal I|>d$. This proves equivalence here. Given the set of failing rows $D=\rho(F)$, returning $\{T:\rho(T)\subseteq D\}$ recovers $F$, including the empty set.

The paper orders vertices by nondecreasing level count. Renumbering vertices and columns together merely renames the edges and interactions. It preserves all covering row sets, so we keep the grid order.

**Lower bound.** Suppose $|\rho(T)|\le d$. In each row covering $T$, choose the interaction on another edge in that row. The grid has more than one edge, so this is always possible. Removing duplicates leaves at most $d$ interactions, all different from $T$, whose union covers $\rho(T)$. This contradicts (1). Every interaction therefore occurs at least $\lambda$ times. The $W$ interactions on a maximum-product edge partition the rows, giving $N\ge\lambda W$. This is the grid case of [Lemma 3.1 and Theorem 3.2](https://www.aimspress.com/aimspress-data/era/2025/11/PDF/era-33-11-292.pdf#page=9).

**Layer criterion.** Partition the array into $\lambda$ layers with these properties.

1. Every layer covers all level pairs on every edge.
2. Any two rows from different layers agree at both endpoints of at most one edge.

To prove (1), fix $T\notin F$. Another interaction on the same edge cannot occur together with $T$. An interaction $U\in F$ on another edge can occur with $T$ in at most one layer. Otherwise, choosing one joint occurrence from each of two layers gives two rows agreeing on both edges. Even if $U$ covers many rows of $T$ in that layer, the entire fault set can obstruct at most $d$ layers. At least one layer remains, and it contains a row covering $T$ and avoiding $F$. The reverse implication follows from the definition of a union.

With $W$ rows per layer the bound is attained. Each maximum-product edge then gives a bijection in every layer, distinguishing rows within that layer. Property 2 and the presence of at least two edges distinguish rows from different layers. No test row is repeated.

## 2. Theorem A — compact labels

### 2.1 Recovering an edge from its two labels

Write $[a]_b$ for the least nonnegative residue of $a$ modulo $b$. Define

$$
R=[i+j]_4,\qquad S=[j]_2.
$$

Assign black vertices the label $\alpha=(R,S,\lfloor i/4\rfloor)$ and white vertices the label $\beta=(R,S,\lfloor j/2\rfloor)$. Let $A,B$ be the respective numbers of labels used. Each side has only two possible values of $R$. In every block of four rows the black vertices use at most four pairs $(R,S)$. For a white vertex, $(S,\lfloor j/2\rfloor)$ encodes the column $j$. Consequently,

$$
A\le4\lceil m/4\rceil,\qquad B\le2n. \tag{2}
$$

**Lemma.** The ordered pair $(\alpha_b,\beta_w)$ uniquely determines an edge $bw$.

The residue $[R_w-R_b]_4$ is 1 or 3 and hence gives the sign of the step, positive or negative respectively. If $S_w=S_b$, the step changes the row. Otherwise it changes the column. We now know the direction $(\delta_i,\delta_j)$. Read $j_w$ from the white label and set $j_b=j_w-\delta_j$. The black label gives $\lfloor i_b/4\rfloor$, and $[i_b]_4=[R_b-j_b]_4$ determines the position within the block. Thus we recover the black vertex and, by the direction, the white vertex. This argument applies both to incident and to disjoint edges.

### 2.2 Turning labels into columns

**Theorem A.** Let $p,q$ be prime powers with $p\ge A$, $q\ge B$ and $1\le d<\min(p,q)$. There is an optimal array with $p$ levels at black vertices, $q$ levels at white vertices and $\lambda pq$ rows.

Number the labels on each side separately in lexicographic order starting at zero. Map them injectively into $\mathbb F_p$ and $\mathbb F_q$, writing their images as $a_b$ and $c_w$. Choose $\lambda$ distinct elements $\tau_t$ in the first field and $\lambda$ distinct elements $\sigma_t$ in the second, indexed by $0\le t\le d$. In layer $t$, run over $(x,y)\in\mathbb F_p\times\mathbb F_q$ and set

$$
M_{t,x,y}(b)=x+\tau_t a_b,\qquad
M_{t,x,y}(w)=y+\sigma_t c_w. \tag{3}
$$

The fields may have different characteristics. All operations stay within their respective fields. For existence see [K. Conrad, Finite Fields, Section 1](https://kconrad.math.uconn.edu/blurbs/galoistheory/finitefields.pdf). The [implementation](fields.py) constructs extension fields using irreducible polynomials over prime fields and encodes the coefficient digits as integers. It uses the field element with code $t$ for each layer parameter. In particular, layers 0 and 1 use the field elements 0 and 1.

**Proof.** Fix a layer and an edge. The two translations in (3) give a bijection on the level pairs. If rows from layers $t\ne t'$ agree on both ends of an edge, then

$$
a_b=(x'-x)/(\tau_t-\tau_{t'}),\qquad
c_w=(y'-y)/(\sigma_t-\sigma_{t'}).
$$

Both denominators are nonzero. Thus the rows determine at most one pair of labels and, by the lemma, at most one edge. The layer criterion applies and $W=pq$.

The equal-level case $p=q$ is also valid and can serve as a base for Theorem C. When $p\ne q$, the side with more levels has at least two vertices. Covering every level pair on those two vertices at least $\lambda$ times would already require $\lambda\max(p,q)^2>\lambda pq$ rows. Restricting a complete-graph detecting array on the same vertices to grid edges therefore cannot attain this bound.

### 2.3 Counting maximum-product edges

**Corollary.** In any array attaining the bound, let $E_*$ be the set of edges with $v_bv_w=W$. Then

$$
d\,|E_*|\le(d+1)W-1. \tag{4}
$$

Fix a row $r$. The interaction it contains on each maximum-product edge occurs in exactly $d$ other rows. These sets of $d$ rows are pairwise disjoint. Otherwise, two interactions $T,U$ on different maximum-product edges would share $r$ and another row. Then $U$ would cover at least two rows of $T$. For each of the at most $d-1$ remaining rows of $T$, choose another interaction as in the lower-bound proof. Together with $U$, these would contradict (1). Only $N-1$ rows other than $r$ are available, proving (4).

For the square family, $W=2L^2$ and $|E_*|=2L(L-1)$. At $d=L-1$ the ratio of the actual edge count to the real-valued upper bound in (4) is $2L(L-1)^2/(2L^3-1)$, which tends to 1. This asymptotic comparison concerns the edge count when all edges attain the maximum product. The row count is exactly optimal for each instance. If both $d$ and the maximum level count are bounded, then so is the optimal row count. Only finitely many distinct interaction supports are possible, so unbounded growth requires larger level counts.

## 3. Theorem B — inequivalent columns

Theorem A allows nonadjacent vertices on the same side to share a label. The following construction adds a second coordinate so that no two columns coincide even after independent permutations of their levels.

**Theorem B.** Let $h$ be an odd prime, $2\le m\le4h$, $2\le n\le2h$, and $p,q\ge4$ be prime powers. Suppose $1\le d<\min(p,q,h)$. With $P=ph$ black levels and $Q=qh$ white levels there is an optimal array of $\lambda PQ$ rows whose columns are pairwise inequivalent.

### 3.1 Construction

Retain $R,S$ and use only these two coordinates for the first label. On each side, $2\lfloor R/2\rfloor+S$ encodes the pair injectively. Again write $a_b,c_w$ for the corresponding field elements. Define

$$
I=[\lfloor(i+j)/4\rfloor]_h,\qquad J=\lfloor j/2\rfloor.
$$

Here $0\le J<h$. The tuple $(R,S,I,J)$ determines the vertex, since $j=2J+S$ and $i=[4I+R-j]_{4h}$. For an edge in direction $(\delta_i,\delta_j)$ from black to white we have, in $\mathbb F_h$,

$$
I_w=I_b+\eta,\qquad J_w=J_b+\theta,
$$

where $\eta=\lfloor(R_b+\delta_i+\delta_j)/4\rfloor$ and $\theta=\lfloor(S_b+\delta_j)/2\rfloor$. Taking floors accounts for borrowing on negative steps.

Choose a nonsquare $\kappa\in\mathbb F_h^\times$. Every nonzero square has exactly two square roots $z,-z$, so there are $(h-1)/2$ nonzero squares. The program chooses the first nonzero $\kappa$ for which $\kappa^{(h-1)/2}\ne1$. By Fermat's little theorem every nonzero square is a root of $X^{(h-1)/2}-1$. They already account for as many roots as the degree, so the test is exact.

In layer $t=0,\ldots,d$, run over $(x,y,u,w_0)\in\mathbb F_p\times\mathbb F_q\times\mathbb F_h^2$. Use the same layer encodings as in (3) for the first two fields and the integer $t$ modulo $h$ for the last field. Let $\epsilon$ be 1 when $t=1$ and $x=0$, and 0 otherwise. Set

$$
\begin{aligned}
M(b)&=(x+\tau_t a_b,\ u+tI_b+\epsilon J_b),\\
M(w)&=(y+\sigma_t c_w,\ w_0+tJ_w+\kappa\epsilon I_w).
\end{aligned}
$$

Encode a pair $(z,r)$ as $h\cdot\mathrm{code}(z)+r$.

### 3.2 Optimality

Fix a layer and an edge. The first coordinates of a prescribed pair of endpoint symbols determine $x,y$ and hence $\epsilon$. The second coordinates then determine $u,w_0$. Thus every edge gives a bijection in each layer.

Suppose two rows from different layers agree on an edge. As in Theorem A, their first coordinates determine $(R,S)$ on each side. Hence the direction, $\eta$ and $\theta$ are known. Write $\Delta$ for the first row's parameter minus the second row's parameter. Equality of the second coordinates yields

$$
\begin{pmatrix}
\Delta t&\Delta\epsilon\\
\kappa\Delta\epsilon&\Delta t
\end{pmatrix}
\begin{pmatrix}I_b\\J_b\end{pmatrix}
=
\begin{pmatrix}
-\Delta u\\
-\Delta w_0-\Delta t\,\theta-\kappa\Delta\epsilon\,\eta
\end{pmatrix}.
$$

Since $d<h$, we have $\Delta t\ne0$ in $\mathbb F_h$. If $\Delta\epsilon=0$, the determinant is a nonzero square. Otherwise a zero determinant would imply $\kappa=(\Delta t/\Delta\epsilon)^2$, contradicting the choice of $\kappa$. Thus $(I_b,J_b)$ has at most one solution. The black vertex and the direction determine the edge. The layer criterion proves (1), and the row count is $\lambda pqh^2=\lambda W$.

### 3.3 Inequivalence of columns

In layer 0 all black columns give $(x,u)$ and all white columns give $(y,w_0)$. The two sides take every pair of symbols, ruling out a permutation between columns on opposite sides. Each column already uses its entire alphabet in layer 0. Consequently, any permutation relating two columns on the same side must be the identity.

Consider layer 1. If two black columns agree, their first coordinates give the same $(R,S)$. Taking $x\ne0$ in the second coordinate gives the same $I$. Taking $x=0$ then gives the same $J$. For white columns the same choices first recover $J$ and then $I$, since $\kappa\ne0$. The tuple determines the vertex, proving the claim.

For example, fix $p=4,q=5$ and let the odd prime $h$ grow. The full $4h\times2h$ rectangle works for every $d\in\{1,2,3\}$ with $d<h$. Allowing $p,q,h$ to grow also permits unbounded $d$.

## 4. Theorem C — splitting levels at individual vertices

The argument also works for base arrays of this type on bipartite graphs with at least two edges and no isolated vertices. These assumptions retain the lower-bound and column arguments. The largest black and white level counts may occur at nonadjacent vertices.

**Theorem C.** Suppose a base array satisfies the layer criterion and each base level pair appears exactly once on each edge in each layer. Write $P,Q$ for the two base level counts and $b_z$ for the count at vertex $z$. Choose $v_z\ge b_z$ and partition the $v_z$ symbols into $b_z$ disjoint nonempty groups, one per base symbol. For base row $r$, let $s_z(r)$ be the size of the selected group at $z$. Fix an edge $b_*w_*$ with $v_{b_*}v_{w_*}=W$. If every base row satisfies

$$
C_r:=s_{b_*}(r)s_{w_*}(r)\ \ge\ s_b(r)s_w(r)
\quad\text{for every }bw\in E, \tag{5}
$$

then there is an optimal array with $\lambda W$ rows for the new level vector.

**Construction.** Replace row $r$ by $C_r$ rows indexed by $k=0,\ldots,C_r-1$. Use the group selected at each vertex by the base row. Number symbols within each group starting at zero. At black and white vertices respectively, take the indices

$$
\left\lfloor k\,s_b(r)/C_r\right\rfloor,\qquad [k]_{s_w(r)}. \tag{6}
$$

**Proof.** For an edge $bw$ let the group sizes be $a,c$. Condition (5) gives $C_r\ge ac$. For any fixed black index $u$, the eligible values of $k$ form the interval

$$
\lceil uC_r/a\rceil\le k<\lceil (u+1)C_r/a\rceil.
$$

It contains at least $\lfloor C_r/a\rfloor\ge c$ consecutive integers, so the white index takes all $c$ residues. This covers all within-group pairs for every edge in the block. Every full symbol pair belongs to a unique base pair, giving coverage of all target interactions in each layer. Agreement on an edge across two layers projects to agreement on that edge in the base array. The second property of the layer criterion is therefore preserved.

In each layer, every pair of base symbols on $b_*w_*$ occurs exactly once. If $s_{z,a}$ denotes the size of the group for base symbol $a$ at $z$, the layer length is

$$
\sum_{r\text{ in the layer}} C_r
=\left(\sum_{a=0}^{P-1}s_{b_*,a}\right)
 \left(\sum_{c=0}^{Q-1}s_{w_*,c}\right)
=v_{b_*}v_{w_*}=W.
$$

This proves detection and optimality. If several edges attain $W$, we may check (5) with any one of them. Each such edge has the same sum of group-size products in a layer. Once one dominates the others row by row, equality of the sums forces equality in every row.

**Column inequivalence is preserved.** Keep only the row $k=0$ in each expanded block. Equation (6) selects the first symbol of each group. Distinct groups have distinct first symbols, so the partition of the retained rows induced by each column is exactly its base partition. If two expanded columns were equivalent after relabeling, their restricted partitions would agree. Every base symbol occurs, so the base columns would also be equivalent. Starting with Theorem B therefore preserves pairwise inequivalence under expansion.

### Useful choices of level counts

- For $v_z=b_z u_z$ with arbitrary positive integers $u_z$, split into equal groups. Condition (5) holds automatically and $W=PQ\max_{bw\in E}u_bu_w$. The two largest multipliers need not be adjacent.
- For unequal groups the generator uses integer division of $v_z$ by $b_z$. The first $v_z\bmod b_z$ groups have one extra symbol. The rest have size equal to the quotient. Symbols are consecutive within each group. The generator checks (5) for each base row. In particular, increasing the counts at the two ends of any chosen edge independently while leaving all other counts unchanged always works. All groups away from those endpoints have size one.
- Every vertex can have its own distinct count. Put $D=\operatorname{lcm}(P,Q)$, number the vertices in row-major order starting at $\ell_z=1$ for the first vertex, and take $v_z=D\ell_z$. This is a special case of equal groups at each vertex.

Condition (5) is sufficient. Failure of a particular grouping leaves other groupings and other optimal constructions possible.

## 5. Related work

- [Zhang, Shi and Yi (2025), Sections 3–5](https://www.aimspress.com/aimspress-data/era/2025/11/PDF/era-33-11-292.pdf#page=11) give the lower bound for mixed-level detecting arrays on graphs and a sufficient condition using simple mixed covering arrays. Their constructions include paths, cycles and binary trees. [Section 5](https://www.aimspress.com/aimspress-data/era/2025/11/PDF/era-33-11-292.pdf#page=18) identifies grids as a direction for further work. In A and B each edge gives a bijection within a layer, and two rows from different layers agree on at most one edge. These arrays are simple in the sense of Definition 4.1. Optimal detection then follows from their Theorem 4.1. Section 1 above gives a direct proof of (1).
- [Wang, Shi, Tsuchiya and Zhang (2025), Theorem 3.4](https://www.aimspress.com/aimspress-data/era/2025/5/PDF/era-33-05-147.pdf#page=9) establish the equivalence of simple orthogonal arrays and detecting arrays attaining the bound for equal-level graphs. Here the two sides may have different numbers of levels. In C, rows within one layer may agree on multiple edges, so the necessity result for equal levels does not transfer directly.
- The labeling in A uses the idea of [harmonious coloring](https://doi.org/10.1137/0604032). Disjoint color sets for the two sides ensure that an ordered label pair can be read unambiguously. Each color pair occurs on at most one edge. Given such labels, copying the columns of a complete bipartite construction to vertices of the corresponding colors gives an array on the grid. Section 2 supplies explicit coordinate labels, direction recovery and bounds on both label counts. B adds a second coordinate and a nonsquare to distinguish all columns.
- [Meagher, Moura and Zekaoui (2007)](https://doi.org/10.1002/jcd.20149) give optimal mixed covering arrays on bipartite graphs. This explains why the within-group coverage in (6) can attain the maximum product of group sizes. [Shi, Tang and Yin (2014), Section 5.1](https://arxiv.org/pdf/1408.3205#page=11) study Kronecker products for optimal mixed-level detecting arrays. Equal groups admit a product interpretation using the base array and an ordinary covering array. The row-dependent group sizes, condition (5) and the cross-layer argument also cover cases where the resulting array fails simplicity, such as the [105-row example](examples/split.csv).

These constructions establish existence under the stated hypotheses. They make no claim of publication priority or of a classification for arbitrary level vectors.
