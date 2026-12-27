# Theorem B and the edge bound · 定理 B 与边数界

[GridMDAExtra.lean](GridMDAExtra.lean) imports [GridMDA.lean](GridMDA.lean).  
对照版本 / Baseline `eaba66415651cefde8339256cd8c297154d424fd`  
[中文命题](证明.md) · [English statements](PROOF.en.md)

## 中文

本补充沿用原文件的图、按顶点指定的水平、交互和检测定义。下表的定理位于 `GridMDA.Extension` 命名空间。

| 对照 | 结论 |
| --- | --- |
| §1 式 (1) | `exact_iff` 证明有至少 `d+1` 个不同合法交互时，检查恰好 `d` 个**互异**故障等价于检查至多 `d` 项、允许重复的故障表。先去重，再避开目标补齐。`exact_iff_edge` 只需一条边的水平乘积大于 `d`。 |
| §2.3 式 (4) | `support_bound`、`unique_agreement` 和 `edge_bound` 适用于任意达界检测表。若 `N=(d+1)W`、`W>0` 且每条边都有另一条边可选，则任意 `k` 条不同的最大乘积边满足 `d·k ≤ (d+1)W−1`。取全部这样的边即为式 (4)。 |
| §3 定理 B | `Twin.certify` 验证给定非平方元的显式表。`Twin.theoremB` 证明存在性。表的行指标为 `Fin (d+1) × (Fin (p·h) × Fin (q·h))`。同一张表满足逐层双射、跨层分离、检测性与列区分性。最优下界对按恰好 `d` 项定义的任意竞争表成立。 |
| §3.3 列置换 | `Twin.columns` 用各列诱导的行划分证明两两不等价。`rename_injective` 允许每列独立选择到公共字母表的任意单射，涵盖取值置换。 |
| §4 分组 | `split_columns` 证明只要保留每个基础行对应的组内首符号行，列区分性就传给展开表。式 (6) 的 `k=0` 行正有此性质。该引理适用于不同组长。 |

定理 B 取 `2 ≤ m ≤ 4h`、`2 ≤ n ≤ 2h`、`p,q ≥ 4`、奇素数 `h`，原文范围是 `1 ≤ d < min(p,q,h)`。第二坐标在模 `h` 整数上直接证明。平方映射把 1 与 −1 映到同一值，由有限计数得到非平方元。`Twin.transport` 从相同标签恢复两条边的坐标差，包括借位。`Twin.matrix` 用模素数的消去律证明齐次差方程只有零解。区分同侧两列时，先在第 0 层匹配一个符号，再在第 1 层分别取 `x=0` 和 `x≠0`。

**代数范围**　第一坐标沿用 `Shifts`。`Twin.prime_case` 对任意符合范围的三个素数直接构造。`Twin.field_case` 对素数幂接受原文件 `Arithmetic` 的运算和定律。这里没有构造所有素数幂阶有限域，也没有形式化程序选择首个非平方元的过程。非平方元存在性本身已证明。

**实例**　`Twin.distinct540` 验证 [distinct.json](examples/distinct.json) 的 12×6 网格、`d=2`、`p=4`、`q=5`、`h=3`、`κ=2`。采用已验证的四元域运算和模 5 平移。72 列在独立重命名后仍两两不同，最优行数为 `3·12·15=540`。形式化对象是公式定义的表。CSV 的读取、行序和 Python 程序等价性没有纳入证明。

## English

All names below are in `GridMDA.Extension`.

* **Section 1.** Given at least `d+1` legal interactions, `exact_iff` connects the injective exactly-`d` enumeration to (1), including repeated entries and the empty list. It removes duplicates and pads while avoiding the target. One edge with product above `d` suffices by `exact_iff_edge`.
* **Section 2.3.** For any detecting table attaining `N=(d+1)W` with positive `W` and an alternative edge available for every edge, `edge_bound` proves `d·k ≤ (d+1)W−1` for any injective listing of `k` maximum-product edges. Listing all of them gives (4). The proof needs no layered structure.
* **Section 3.** For `2 ≤ m ≤ 4h`, `2 ≤ n ≤ 2h`, `p,q ≥ 4`, odd prime `h` and `1 ≤ d < min(p,q,h)`, `Twin.certify` checks the construction with any nonsquare. `Twin.theoremB` supplies existence. A single table with row type `Fin (d+1) × (Fin (p·h) × Fin (q·h))` has bijective layers, cross-layer separation, detection and distinct column partitions. The lower bound allows arbitrary competitors satisfying exactly-`d` detection.
* **Section 3.3.** `Twin.columns` uses the two settings of the toggle at layer one, after matching symbols in layer zero. `rename_injective` allows independent injective recodings into a common alphabet, including permutations.
* **Section 4.** `split_columns` transfers distinctness to any table retaining the first-symbol row from every expansion block. This is the `k=0` slice of (6). The lemma takes that slice as a hypothesis.

The fine coordinate uses modular arithmetic. `Twin.nonsquare_exists` uses the collision of 1 and −1 under squaring. `Twin.transport` accounts for coordinate carries and borrows. `Twin.matrix` derives triviality of the homogeneous system from prime cancellation and nonsquareness. The coarse coordinates use the existing `Shifts` interface. `Twin.prime_case` is a concrete family for arbitrary prime moduli. `Twin.field_case` takes the operations and laws of `Arithmetic` as inputs for prime powers. General finite-field existence and the program's search for the first nonsquare are outside this file.

`Twin.distinct540` specializes the formulas to [distinct.json](examples/distinct.json) with `m=12, n=6, d=2, p=4, q=5, h=3, κ=2`, using the verified four-symbol arithmetic and modular shifts modulo 5. All 72 columns remain distinct and the row optimum is 540. The Lean proof concerns the constructed table. It does not parse CSV or establish program equivalence or a particular CSV row order.

## 复验 / Reproduction

Lean 4.24.0. 同一空目录只需放入两个 Lean 源文件，按顺序运行。Start with both Lean files in the same directory. Build the original module first. No external packages are required.

PowerShell

```powershell
$env:LEAN_PATH = "."
lean -j1 -o GridMDA.olean GridMDA.lean
lean -j1 GridMDAExtra.lean
```

POSIX shell

```sh
lean -j1 -o GridMDA.olean GridMDA.lean
LEAN_PATH=. lean -j1 GridMDAExtra.lean
```

两步退出码均为 0。第一步输出见 [FORMAL.md](FORMAL.md)。Both commands exit with status 0. The original module prints the axiom reports in [FORMAL.md](FORMAL.md). The second command prints the following.

```text
'GridMDA.Extension.exact_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'GridMDA.Extension.exact_iff_edge' depends on axioms: [propext, Classical.choice, Quot.sound]
'GridMDA.Extension.support_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'GridMDA.Extension.unique_agreement' depends on axioms: [propext, Classical.choice, Quot.sound]
'GridMDA.Extension.edge_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'GridMDA.Extension.Twin.nonsquare_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'GridMDA.Extension.Twin.matrix' depends on axioms: [propext, Classical.choice, Quot.sound]
'GridMDA.Extension.Twin.transport' depends on axioms: [propext, Classical.choice, Quot.sound]
'GridMDA.Extension.Twin.columns' depends on axioms: [propext, Classical.choice, Quot.sound]
'GridMDA.Extension.rename_injective' does not depend on any axioms
'GridMDA.Extension.Twin.certify' depends on axioms: [propext, Classical.choice, Quot.sound]
'GridMDA.Extension.Twin.theoremB' depends on axioms: [propext, Classical.choice, Quot.sound]
'GridMDA.Extension.Twin.field_case' depends on axioms: [propext, Classical.choice, Quot.sound]
'GridMDA.Extension.Twin.prime_case' depends on axioms: [propext, Classical.choice, Quot.sound]
'GridMDA.Extension.Twin.distinct540' depends on axioms: [propext, Classical.choice, Quot.sound]
'GridMDA.Extension.split_columns' does not depend on any axioms
```
