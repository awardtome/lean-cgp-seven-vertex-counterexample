# A Seven-Vertex Counterexample to the Rhombus Conjecture for Chordal Graph Polytopes（弦图多面体菱形猜想的七顶点反例）

**Zuan Fan (范祖桉), Hainan Normal University (海南师范大学)**

Linusson and Restadh's [Conjecture 3.4](https://arxiv.org/html/2305.05275) asks whether the rhombus criterion decides adjacency in the chordal graph polytope. We give two seven-vertex chordal graphs whose clique-incidence vectors are not adjacent, even though there is no alternative vertex pair with their sum. This improves the [eight-vertex certificate](https://github.com/awardtome/lean-cgp-eight-vertex-counterexample). Together with the original authors' reported six-vertex computation, it establishes that seven is the smallest possible size. Lean checks the upper bound in this repository; the lower bound is from [Section 5 of the original paper](https://arxiv.org/html/2305.05275#S5).

## Proofs and reproducibility

- [PROOF.md](PROOF.md) gives the full conventional proof with five small graphs, a clique-vector identity, and a two-case exclusion of alternative pairs. No program is needed to read this proof.
- [Counterexample.lean](Counterexample.lean) formalizes the chordal graph polytope and proves `ChordalRhombus7.rhombus_conjecture_false` for its actual extreme points. Lean checks both parts of the certificate: the endpoint segment is not a face, and no other pair of extreme points has the same sum. The finite checks use kernel-checked `decide`; the printed axiom dependencies are the standard `propext`, `Classical.choice`, and `Quot.sound`.
- [verify.py](verify.py) independently checks the identity and chordality and exhausts all 65,536 unordered partitions of the 17 union edges using the Python standard library.

From a clone, with Lean's `elan` toolchain manager and Python 3.10+:

```sh
lake update
lake exe cache get Mathlib.Analysis.Convex.Extreme Mathlib.Data.Fintype.Basic Mathlib.Data.Finset.Max Mathlib.Data.Real.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.FinCases
lake env lean -E warning Counterexample.lean
python3 verify.py
```

Lean version: 4.24.0. Mathlib is pinned in `lakefile.toml`.

## 中文摘要

我们将弦图多面体菱形判据的反例从八个顶点缩至七个。两个端点的线段不是多面体的一条边，但也找不到另一对顶点具有同样的向量和。因此该判据不能检出所有不相邻的顶点对。常规证明见 [PROOF.md](PROOF.md)，形式化证明见 [Counterexample.lean](Counterexample.lean)。结合原文第 5 节对六个顶点的穷举验证，七是最小规模。这里的 Lean 只验证七顶点反例。
