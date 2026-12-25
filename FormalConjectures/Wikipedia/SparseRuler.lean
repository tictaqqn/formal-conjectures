/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil
public import FormalConjectures.ErdosProblems.«170»


/-!
# Sparse Ruler

A sparse ruler of length $L$ is a sequence of marks $0 = a_1 < a_2 < \dots < a_m = L$.
A distance $k \in \mathbb{N}$ can be measured if there are $i, j \in \{1, \dots, m\}$, such that
$k = a_j - a_i$.

One question concerns the structure of *optimal* rulers. Wichmann [Wi63] gave a parametric family of
sparse rulers and speculated that every sufficiently large optimal ruler is of his type. This is
false [An26]. The Wikipedia article records that no optimal ruler of length $1, 13, 17, 23$ or
$58$ is a Wichmann ruler, and that every other optimal length up to $213$ is attained by one;
non-Wichmann optimal rulers also occur alongside Wichmann ones at lengths $9, 29, 50$ and $68$.

The asymptotic growth of the minimal number of marks of an optimal ruler of length $L$ — i.e.
the limit of $l(n)^2 / n$, known to lie in $[2.434\ldots, 2.4368]$ [Ma26] — is the subject of
`FormalConjectures.ErdosProblems.«170»` (there phrased via $F(N)/\sqrt{N}$), and is not
restated here.

*References:*
- [An26] *A strict upper bound for restricted sparse rulers*, anonymous preprint (2026),
  [doi:10.5281/zenodo.24646267](https://doi.org/10.5281/zenodo.24646267)
- [No26] The GitHub user NOELOO6, Lean disproof of `wichmann_conjecture` (2026), [open-math-agents](
  https://github.com/lefttosolve2/open-math-agents/blob/4893a693d0b1191dca7eae1a1127287cdea01943/proofs/SparseRuler.wichmann_conjecture.lean#L5060)
- [Er26] Eriksson, Lluis, *A Sharp Improvement and First Public Lean 4 Formalization for Erdős
  Problem #170* (2026), with a Lean proof, [erdos-170-sparse-rulers](
  https://github.com/lluiseriksson/erdos-170-sparse-rulers/blob/78466a7a3ed5cccfafe17f931e53a379cf41af1a/SparseRulers/Main.lean)
- [Ma26] Martini, Nicolas Fernando, *End-to-End Lean 4 Kernel-Verified Upper Bounds for Restricted
  Sparse Rulers* (2026), Lean development, [erdos-170-sparse-rulers](
  https://github.com/rolottr/erdos-170-sparse-rulers/blob/46529002aa9eb167ed71b7ffe0e2e73f70f68da8/Solution.lean)
- [Wi63] Wichmann, B. "A note on restricted difference bases." Journal of the London
  Mathematical Society 38 (1963): 465-466.
- [Wikipedia](https://en.wikipedia.org/wiki/Sparse_ruler)
-/

@[expose] public section

namespace SparseRuler

/-- A ruler is described by its list of *segment lengths* (gaps) `g`, so that its marks are
the partial sums $0 = m_0 < m_1 < \cdots < m_n = L$, where $n$ (`g.length`) is the number of
segments and $L$ (`g.sum`) is the length. -/
def marks (g : List ℕ) : Finset ℕ :=
  (Finset.range (g.length + 1)).image (fun i => (g.take i).sum)

/-- A ruler is *complete* (a perfect ruler) if its marks form a difference basis for
$\{0, 1, \ldots, L\}$, i.e. every distance $k \le L$ is the difference of two marks. This is
`Finset.IsDifferenceBasis` applied to the marks. -/
def IsComplete (g : List ℕ) : Prop :=
  (marks g).IsDifferenceBasis (Finset.range (g.sum + 1))

/-- A complete ruler is *minimal* if no complete ruler of the same length $L$ has fewer marks
(equivalently, fewer segments). -/
def IsMinimal (g : List ℕ) : Prop :=
  IsComplete g ∧ ∀ g' : List ℕ, IsComplete g' → g'.sum = g.sum → g.length ≤ g'.length

/-- A complete ruler is *maximal* if no complete ruler with the same number of marks
(equivalently, the same number of segments) has greater length. -/
def IsMaximal (g : List ℕ) : Prop :=
  IsComplete g ∧ ∀ g' : List ℕ, IsComplete g' → g'.length = g.length → g'.sum ≤ g.sum

/-- A ruler is *optimal* if it is both minimal and maximal. -/
def IsOptimal (g : List ℕ) : Prop := IsMinimal g ∧ IsMaximal g

/-- The *Wichmann ruler* $W(r, s)$ [Wi63], given by its segment-length sequence
$$1^r,\; (r+1),\; (2r+1)^r,\; (4r+3)^s,\; (2r+2)^{r+1},\; 1^r,$$
where $a^b$ denotes $b$ consecutive segments of length $a$. -/
def wichmannGaps (r s : ℕ) : List ℕ :=
  List.replicate r 1 ++ [r + 1] ++ List.replicate r (2 * r + 1) ++
    List.replicate s (4 * r + 3) ++ List.replicate (r + 1) (2 * r + 2) ++ List.replicate r 1

/-- The Wichmann ruler $W(r, s)$ has $4r + s + 2$ segments, hence $4r + s + 3$ marks [Wi63]. -/
@[category API, AMS 5]
lemma wichmannGaps_length (r s : ℕ) : (wichmannGaps r s).length = 4 * r + s + 2 := by
  simp only [wichmannGaps, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil]
  omega

/-- The Wichmann ruler $W(r, s)$ has length $4r(r + s + 2) + 3(s + 1)$ [Wi63]. -/
@[category API, AMS 5]
lemma wichmannGaps_sum (r s : ℕ) :
    (wichmannGaps r s).sum = 4 * r * (r + s + 2) + 3 * (s + 1) := by
  simp only [wichmannGaps, List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil,
    smul_eq_mul]
  ring

/-- **Wichmann's conjecture on optimal rulers.** Every optimal ruler of sufficiently large
length is a Wichmann ruler $W(r, s)$ (up to reflection, i.e. reversing the segment list).
Posed by Wichmann [Wi63]. The Wikipedia article records that no optimal ruler of length
$1, 13, 17, 23$ or $58$ is a Wichmann ruler, and that every other optimal length up to $213$ is
attained by one; non-Wichmann optimal rulers also occur alongside Wichmann ones at lengths
$9, 29, 50$ and $68$.

This is false. An anonymous preprint [An26, Theorem 1] constructs complete rulers of arbitrarily
large length $N$ with at most $\sqrt{2.992 N}$ marks. A Wichmann ruler of length $N$ with $m$ marks
satisfies $3N \le m^2 + m - 2$. So, for large $N$, the longest complete rulers with the same number
of marks are optimal but are not Wichmann rulers. The Lean disproof [No26] uses the rulers of
Eriksson [Er26]. -/
@[category research solved, AMS 5]
theorem wichmann_conjecture :
    ¬ ∃ N : ℕ, ∀ g : List ℕ, IsOptimal g → N < g.sum →
      ∃ r s : ℕ, g = wichmannGaps r s ∨ g = (wichmannGaps r s).reverse := by
  sorry

end SparseRuler
