# Grid MDA in Lean 4 · 网格检测数组的 Lean 验证

[GridMDA.lean](GridMDA.lean) · [中文原命题](证明.md) · [English statements](PROOF.en.md)  
对照版本 / Source revision `6dd22b8936081db573efaa38544b3cd16a5c4c2c`

## 证明范围

`Optimal G v u d e` 同时给出一张有 `(d+1) · v(b_e) · u(w_e)` 行的检测表、边 `e` 取得最大乘积的证明，以及任意检测表行数不低于该数的证明。表的黑白列按顶点分别取值，行号和列取值都用 `Fin`。主结果对有限矩形不要求正方形、两侧水平相同或最大水平顶点相邻。

| 原文 | Lean 结论 |
| --- | --- |
| §1 式 (1) | `Detects` 逐个量化长度至多为 `d` 的故障表和目标交互。允许空表和重复项，因而覆盖同样大小限制下的所有集合。交互含边标识。 |
| §1 下界与分层判据 | `manyRows` 和 `lower` 在有另一条边可用时，为任意表的每个交互取得至少 `d+1` 个互异行号，再按边计数。`layerCriterion` 只需要逐层全覆盖、跨层两行至多同意一条边。 |
| §2 定理 A | `Grid.recover`、`Grid.labels` 从实际坐标证明标签对唯一恢复边，满足式 (2) 的两个界。`Grid.theoremA` 接受两套独立的平移。较紧的实际标签可经 `Labels` 和 `baseLaws` 直接使用。 |
| §2 式 (3) | `affine` 从 `Arithmetic` 列明的加减、分配及消去律推出所需性质。`Grid.modularGrid` 使用普通模运算，要求 1 至 `d` 的每个整数都与各模数互素。`Grid.primeGrid` 从素数的除数定义与 `d < p,q` 证明此条件。 |
| §4 定理 C | `Groups` 指定非空分组、组号和组内编号的互逆关系。`Dominates` 为逐基础行、逐边的式 (5)。`block` 证明式 (6) 覆盖。`theoremC` 以指定边的最终符号对给整层编号，并证明每个所需展开行都能到达。 |
| §4 特例 | `multiples`、`Grid.mixedGrid` 接受逐点独立正倍数和一条倍数乘积最大的边。`endpoints` 允许只对一条边两端做任意正分组。 |

`Examples.small36` 和 `Examples.split105` 分别实例化 [small](examples/small.json) 和 [split](examples/split.json)。二者使用 3×3 的紧凑标签、模 3 运算和已核验运算律的四元域。后者在相邻两点采用组长 (3,2,2) 和 (2,1,1,1)，给出 105 行最优性。行号可重新排列。Lean 没有读取 CSV。

**范围限制**　对一般素数幂，文件把所用运算律作为明确参数，未构造所有有限域。未形式化式 (4)、定理 B 及列置换不等价性、Python 程序与 Lean 定义的等价性。原文的混合水平实例还需最终水平向量非常量。使用原文参数时取 `1 ≤ d < min_z v_z`。文献中恰好 `d` 个故障的版本与式 (1) 等价，原文通过避开目标交互、补足故障集来证明。这一步未单独形式化。

## Scope in English

`Optimal` proves existence at the indicated edge product times `d+1`, maximality of that edge product, and the matching lower bound for every detecting table. A row assigns a legal level to each vertex. Interactions include their edges. Finite lists of at most `d` faults in `Detects` allow repetitions and the empty list, so they express (1) for all the required sets.

* Section 1 is covered by `manyRows`, `lower` and `layerCriterion`. The lower bound is independent of the construction. The criterion allows repeated agreements within a layer.
* For Theorem A, `Grid.recover` and `Grid.labels` prove edge recovery and (2) on the rectangular grid. `Grid.theoremA` uses independent shift families. `affine` derives their properties from explicit arithmetic laws. `Grid.modularGrid` implements cyclic arithmetic when every positive layer difference is coprime to both moduli. `Grid.primeGrid` proves this condition for arbitrary primes larger than `d`.
* Theorem C uses actual row-dependent group lengths. `block` proves coverage by (6). Under (5), `theoremC` indexes the expanded layer by all final pairs on the distinguished edge and proves that every required block index is reached. `Grid.mixedGrid` covers independent positive multiples, with the maximum taken over edges. `endpoints` handles arbitrary partitions at two adjacent vertices.
* `Examples.small36` and `Examples.split105` prove the optima for the supplied 3×3 level matrices using arithmetic modulo 3 and verified operations on four symbols. The 105-row case uses the unequal groups (3,2,2) and (2,1,1,1).

For general prime powers the necessary arithmetic laws are inputs. General finite-field existence, (4), Theorem B, column inequivalence, CSV parsing and correspondence to the Python implementation are outside the formalization. For the original mixed-level setting use a nonconstant level vector and `1 ≤ d < min_z v_z`. The padding argument relating (1) to exactly `d` faults in the cited paper is outside the Lean file.

## 复验 / Reproduction

Lean **4.24.0**, `Init` only. 将单个 Lean 文件复制到空目录也可复验。Run in the repository root or a directory containing just the Lean file.

```sh
lean -j1 GridMDA.lean
```

正常退出码为 0。Expected exit status 0 and the following axiom reports.

```text
'GridMDA.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'GridMDA.layerCriterion' depends on axioms: [propext, Classical.choice, Quot.sound]
'GridMDA.theoremC' depends on axioms: [propext, Classical.choice, Quot.sound]
'GridMDA.Grid.theoremA' depends on axioms: [propext, Classical.choice, Quot.sound]
'GridMDA.Grid.modularGrid' depends on axioms: [propext, Classical.choice, Quot.sound]
'GridMDA.Grid.primeGrid' depends on axioms: [propext, Classical.choice, Quot.sound]
'GridMDA.Grid.mixedGrid' depends on axioms: [propext, Classical.choice, Quot.sound]
'GridMDA.Examples.small36' depends on axioms: [propext, Classical.choice, Quot.sound]
'GridMDA.Examples.split105' depends on axioms: [propext, Classical.choice, Quot.sound]
```
