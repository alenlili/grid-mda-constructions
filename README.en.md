# Optimal mixed-level detecting arrays on rectangular grids

**English** · [中文](README.md) · [Theorems and proofs](PROOF.en.md)

This repository constructs test arrays that identify up to $d$ faulty interactions between neighboring vertices of a rectangular grid. Each column represents a vertex. Each row assigns a level to every vertex. An interaction specifies an edge and a level at each endpoint. Faults can occur on the same edge, on adjacent edges or on disjoint edges. The empty fault set is allowed.

**The lower bound is attainable for an infinite family of rectangles.** Choose $m=2^a$ and $n=2^b$ independently, with $a,b\ge 2$. Color the grid like a checkerboard and assign $m$ levels to black vertices and $2n$ to white vertices. Choose $m\ne 2n$ for a mixed-level array. For every $1\le d<\min(m,2n)$, the minimum number of tests is

$$
N=(d+1)W=2(d+1)mn,\qquad W=\max_{ij\in E}v_iv_j,
$$

where $v_i$ is the number of levels at vertex $i$ and $E$ contains every horizontal and vertical edge.

Zhang, Shi and Yi identify [grids as a research direction](https://www.aimspress.com/aimspress-data/era/2025/11/PDF/era-33-11-292.pdf#page=18) and give the [row lower bound in Theorem 3.2](https://www.aimspress.com/aimspress-data/era/2025/11/PDF/era-33-11-292.pdf#page=9). The [proofs](PROOF.en.md) give three more general constructions and spell out their parameter restrictions.

## Run the examples

Use Python 3.10 or later. All scripts use the standard library. Run the commands from the repository root.

```sh
python -B verify.py examples/small.csv --d 2 --method exact
python -B verify.py examples/split.csv --d 2 --method exact
python -B grid_mda.py examples/square.json
python -B grid_mda.py examples/distinct.json -o distinct.csv
python -B verify.py distinct.csv --d 2 --distinct
python -B -m unittest discover -v
python -B audit.py
python -B independent.py
```

The first two commands check the definition exhaustively. The third prints the size of a square example. The next two generate and verify a table with inequivalent columns. The final three run the unit tests, batch checks and an independent search for counterexamples. The command-line diagnostics are in Chinese. The verification summaries use English field names.

## Decode two faults by hand

[small.csv](examples/small.csv) contains all 36 rows for a $3\times3$ grid with $d=2$. Each of the 12 edges has $3\times4=12$ interactions, giving 144 in total. The column heading `r0c1/4` means that the vertex at row 0, column 1 has levels 0 through 3. Grid coordinates start at 0. Test rows start at 1 and exclude the header.

The letters indicate black and white vertices. The numbers are their labels.

```text
B0  W1  B1
W0  B2  W2
B1  W3  B0
```

Reading edges from black to white gives every label pair in $\{0,1,2\}\times\{0,1,2,3\}$ exactly once. Each of the layers $t=0,1,2$ has 12 rows. For each $x=0,1,2$, cycle through $y=0,1,2,3$. A black column with label $a$ receives $x+ta\bmod 3$. A white column with label $c$ receives the encoding of $y+tc$ in the field of order four. The codes 0, 1, 2 and 3 represent $0,1,\alpha,1+\alpha$, where $\alpha^2=\alpha+1$. Test row 13 has $t=1$ and $x=y=0$, so its entries are the nine label numbers shown above.

Suppose the faults are $T_1$ and $T_2$. Consider a third candidate $U$.

| Candidate | Endpoint assignments | Covering test rows |
|---|---|---|
| $T_1$ | $(0,0)=0,\ (0,1)=0$ | 1, 14, 27 |
| $T_2$ | $(1,1)=0,\ (2,1)=0$ | 1, 20, 34 |
| $U$ | $(2,0)=1,\ (1,0)=1$ | 6, 14, 34 |

The failing rows are $\{1,14,20,27,34\}$. Candidate $U$ occurs in two of them, but test 6 passes. That one passing row rules it out. Among all 144 candidates, only $T_1$ and $T_2$ occur exclusively in failing rows. This is the recovery rule from [Definition 2.1](https://www.aimspress.com/aimspress-data/era/2025/11/PDF/era-33-11-292.pdf#page=5).

## Choose a construction

| Configuration | Grid | Level counts | $d$ | $W$ | Optimal rows | What to check |
|---|---:|---|---:|---:|---:|---|
| [small](examples/small.json) | 3×3 | 3, 4 | 2 | 12 | 36 | [Worked example](examples/small.csv) |
| [split](examples/split.json) | 3×3 | 3, 4, 5, 7 | 2 | 35 | 105 | [Unequal group sizes](examples/split.csv) |
| [remote](examples/remote.json) | 3×3 | 3, 4, 6, 12, 20 | 2 | 120 | 360 | The two largest counts lie on nonadjacent vertices |
| [distinct](examples/distinct.json) | 12×6 | 12, 15 | 2 | 180 | 540 | [All 72 columns](examples/distinct.csv) remain distinct under level permutations |
| [square](examples/square.json) | 8×8 | 8, 16 | 7 | 128 | 1,024 | Every edge attains the maximum product |
| [unique](examples/unique.json) | 3×3 | 3, 4, 6, 8, 9, 12, 15, 16, 18 | 2 | 288 | 864 | [Nine different level counts](examples/unique.csv) |

In `split` the level counts are

```text
7 5 3
4 3 4
3 4 3
```

Split the seven levels into groups of sizes 3, 2, 2 and the five levels into groups of sizes 2, 1, 1, 1. Every other group contains one symbol. The first base row expands into $3\times2=6$ rows. Each base layer expands into $7\times5=35$ rows. The first two rows both give $(0,0,0)$ on the three vertices $(1,1),(1,2),(2,2)$, which span two adjacent edges. The array therefore fails the simplicity condition in Definition 4.1, yet still identifies up to two faults under Definition 2.1.

In `remote` the counts 12 and 20 occur at $(0,0)$ and $(2,1)$. These vertices are nonadjacent. The largest edge product is $6\times20=120$, between $(1,1)$ and $(2,1)$. Using $12\times20$ would double the predicted minimum row count.

### Generator parameters

The [generator](grid_mda.py) reads JSON. Start with any example configuration. The `-o` option creates a new file and refuses to overwrite an existing one.

- `m` and `n` are the numbers of grid rows and columns, both at least 2. The top-left vertex is black. `d` is the maximum number of faults, at least 1.
- **Theorem A.** Omit `h`. Choose prime powers `p` and `q` for the black and white level counts. The bounds $p\ge4\lceil m/4\rceil$ and $q\ge2n$ suffice when both exceed $d$. Smaller values can work because the generator counts the labels actually used. Columns on the same side may coincide.
- **Theorem B.** Supply an odd prime `h`. Require $m\le4h$, $n\le2h$, prime powers $p,q\ge4$ and $d<\min(p,q,h)$. The base level counts are $ph$ and $qh$. Columns remain pairwise inequivalent after relabeling levels.
- **Theorem C.** Add `levels` to either construction. It is an $m\times n$ integer matrix in grid order. Every entry must be at least its base count. Positive multiples always work. For other counts, the generator checks the row-by-row condition (5) in the [proof](PROOF.en.md). Rejection leaves open whether a different grouping or construction would work. The final matrix needs at least two distinct counts to be mixed-level.

## Verification methods

[verify.py](verify.py) reads only the CSV file and $d$. It reconstructs the graph from the header and checks the coordinates, row widths, symbol ranges and row count independently of the generator and [field arithmetic](fields.py).

- **`--method exact`** builds a bit set of covering rows for every valid interaction. It enumerates every fault set of size 0 through $d$, checks both directions of Definition 2.1 for every candidate and checks that different fault sets produce different failing-row sets. With $M$ interactions the number of comparisons is $M\sum_{s=0}^d\binom{M}{s}$. This works in any row order and is practical on small tables.
- **`--method layers`** is the default. It treats each block of $W$ consecutive rows as a layer. It checks full coverage on every edge in every layer and verifies that two rows from different layers agree at both ends of at most one edge. This is a sufficient condition. Shuffling rows can break the layer structure while preserving the detecting property. Add `--distinct` to compare the partitions of rows induced by the columns.
- **[Batch checks](audit.py)** stream CSV text in memory. The layer verifier stores row bit sets for each symbol in each column and edge coverage bit sets for the current layer.
- **[Independent search](independent.py)** reconstructs adjacent vertex pairs, reverses the row order and searches for up to $d$ other interactions that cover each target. At every step it chooses an uncovered row and tries all other interactions covering that row. A branch can stop if the remaining budget times the largest overlap falls short of the number of uncovered rows. This search bypasses the layer verifier. Run without `-O` because the script uses Python assertions.

## Recorded results

The checks ran on Windows with Python 3.12.5 in a single process and thread. Row counts exclude the header. Interactions on different edges always have different identities.

### Exhaustive checks of Definition 2.1

| Grid and construction | $d$ | Rows | Interactions | Fault sets including the empty set | Equivalence checks |
|---|---:|---:|---:|---:|---:|
| 3×3, small | 2 | 36 | 144 | 10,441 | 1,503,504 |
| 3×3, split | 2 | 105 | 189 | 17,956 | 3,393,684 |
| 3×3, Theorem B, $p=4,q=5,h=3$ | 1 | 360 | 2,160 | 2,161 | 4,667,760 |
| 2×2, Theorem A, $p=4,q=5$ | 3 | 80 | 80 | 85,401 | 6,832,080 |

All four passed. The batch script checked the first two and nine rectangles with $2\le m,n\le4$ and $d=1$, for 6,842,052 comparisons. The last two appear in `test_other_exact_cases` in [test_verify.py](test_verify.py). Together they cover **13 distinct instances and 18,341,892 equivalence checks**. All 15 unit tests passed, including tests for decoding, invalid inputs, row permutations and a deliberately duplicated layer.

### Layer checks

The batch ran **281 construction checks** including repeated parameters and covered **529,838,782 cross-layer row pairs**. Each run checked coverage and equality with the row lower bound. The batch also reproduced the `small` and `split` CSV files character for character after normalizing line endings.

| Family | Runs | Parameters |
|---|---:|---|
| Examples | 5 | small, split, remote, distinct, square |
| Compact rectangles | 192 | All $2\le m,n\le9$. Choose the smallest $p$ from 4, 8, 16 meeting $4\lceil m/4\rceil$ and $q$ from 5, 9, 13, 17, 23 meeting the conservative bound $4\lceil n/2\rceil$. Test $d=1,2,\min(p,q)-1$. |
| Inequivalent columns | 12 | Full $4h\times2h$ grids for $(h,p,q)=(3,4,5),(5,5,7),(7,7,8)$. Test every $d=1,\ldots,h-1$ and compare the column partitions. |
| Integer multiples | 36 | Position-dependent multipliers bounded by 1 through 4 on grids of sizes 2×2, 2×3, 3×3, 3×4 and 4×5 |
| Unequal groups | 35 | 3×3 with $d=2$. Vary the first two counts on the top row over 4–10 and 5–9. |
| Large square | 1 | 16×16 with 16 and 32 levels, $d=15$, 8,192 rows |

The largest inequivalent-column case has a 28×14 grid, $d=6$, 19,208 rows, 392 columns, 742 edges and 2,036,048 interactions. All 158,120,256 cross-layer pairs passed. Large instances use the layer criterion. The general conclusions for infinite families follow from the proofs.

The `test_lifted_distinct` unit test checks both the 864-row `unique` table and a 663-row variant of `distinct` with the first two counts changed to 13 and 17. Both pass the layer and column checks. The independent search confirmed all six examples and three additional cases, compared all four supplied CSV files and found three interactions covering a target in the deliberately corrupted array.

## Related work and scope

The review on 2026-12-26 covered [Definition 2.1, Theorem 3.2 and Section 5 of the original paper](https://doi.org/10.3934/era.2025292). The constructions here cover specific infinite families. A classification for arbitrary level vectors remains open in this work. [Section 5 of the proofs](PROOF.en.md#5-related-work) discusses the roles of simplicity, harmonious coloring, bipartite covering arrays and product constructions.

The search included [OpenAlex citations](https://api.openalex.org/works?filter=cites:W4410800059), [Crossref](https://api.crossref.org/works/10.3934/era.2025292), [arXiv](https://arxiv.org/search/?query=detecting+arrays&searchtype=all), and GitHub repositories, [code](https://github.com/search?type=code&q=%22detecting+arrays%22+%22grid%22+%22mixed-level%22), issues, pull requests and commits. Search terms included detecting arrays on graphs, mixed-level, grid, Cartesian product, bipartite, simple orthogonal arrays and harmonious coloring. [Wang et al.](https://doi.org/10.3934/era.2025147) treat equal levels. The abstract of [a later paper on bounds and search](https://doi.org/10.1002/jcd.70022) describes Sperner set systems and tabu search.

No equivalent construction covering the rectangular families and extensions here was found in the material reviewed. Indexing, pagination and abstract-only access to some papers limit this conclusion. No priority claim is made. The cited works belong to their respective authors. This repository contains the derivations, programs and generated data.
