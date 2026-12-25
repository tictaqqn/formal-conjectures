/-
Copyright 2025 The Formal Conjectures Authors.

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

/-!
# Erdős Problem 170

*References:*
- [erdosproblems.com/170](https://www.erdosproblems.com/170)
- [An26] *A strict upper bound for restricted sparse rulers*, anonymous preprint (2026),
  [doi:10.5281/zenodo.24646267](https://doi.org/10.5281/zenodo.24646267)
- [ErGa48] Erdős, P. and Gál, I. S., *On the representation of $1, 2, \ldots, N$ by differences*.
  Nederl. Akad. Wetensch., Proc. 51 (1948), 1155-1158.
- [Er26] Eriksson, Lluis, Lean proofs that $25 F(N)^2 \le 73 N$ and that $16 F(N)^2 \le 39 N$ for
  infinitely many $N$ (2026), [erdos-170-sparse-rulers](
  https://github.com/lluiseriksson/erdos-170-sparse-rulers/blob/78466a7a3ed5cccfafe17f931e53a379cf41af1a/SparseRulers/Main.lean)
  and [erdos-170-autocorrelation](
  https://github.com/lluiseriksson/erdos-170-autocorrelation/blob/5c0be5b9419ee06ef640023ea6cc2b61d3712e3d/AutocorrRulers/Main.lean)
- [Le56] Leech, J., *On the representation of $1, 2, \ldots, n$ by differences*. J. London Math.
  Soc. 31 (1956), 160-169.
- [Ma26] Martini, Nicolas Fernando, *End-to-End Lean 4 Kernel-Verified Upper Bounds for Restricted
  Sparse Rulers* (2026), Lean development, [erdos-170-sparse-rulers](
  https://github.com/rolottr/erdos-170-sparse-rulers/blob/46529002aa9eb167ed71b7ffe0e2e73f70f68da8/Solution.lean)
- [Wi63] Wichmann, B., *A note on restricted difference bases*. J. London Math. Soc. 38 (1963),
  465-466.
-/

@[expose] public section

open scoped Topology

namespace Erdos170

/-- An $N$-perfect ruler is a finite subset $A \subseteq \mathbb{N}$ (the marks), such that each
positive integer $k \leq N$ can be measured, that is, expressed as a difference $k = a_1 - a_0$
with $a_0, a_1 \in A$. The set $A$ is then also called a difference basis w.r.t. $N$. -/
@[reducible]
def PerfectRuler (N : ℕ) (A : Finset ℕ) : Prop :=
  ∀ k ∈ Finset.range (N + 1), ∃ a₀ ∈ A, ∃ a₁ ∈ A, k = a₁ - a₀

/-- We define the set of all $N$-perfect rulers $A$ of length $N$, i.e.
subsets $A \subseteq \{0, \dots, N\}$, s.t. $A$ is $N$-perfect.
This is also called a restricted difference basis w.r.t. $N$. -/
def PerfectRulersLengthN (N : ℕ) :
    Finset (Finset ℕ) := (Finset.range (N + 1)).powerset.filter (PerfectRuler N)

/-- The trivial ruler with all marks $\{0, \dots, N\}$. -/
abbrev TrivialRuler (N : ℕ) : Finset ℕ := Finset.range (N+1)

/-- Sanity Check: the trivial ruler is actually a perfect ruler if $K \geq N$ -/
@[category API, AMS 5]
lemma trivial_ruler_is_perfect (N : ℕ) : TrivialRuler N ∈ PerfectRulersLengthN N := by
    simp only [PerfectRulersLengthN, Finset.mem_filter, Finset.mem_powerset, Finset.range_subset]
    exact ⟨by simp, fun k hk => ⟨0, by simp, k, hk, rfl⟩⟩

/-- We define a function `F N` as the minimum cardinality of an `N`-perfect ruler of length `N`. -/
def F (N : ℕ) : ℕ :=
    Finset.min' (Finset.image Finset.card (PerfectRulersLengthN N))
                (Finset.image_nonempty.mpr ⟨TrivialRuler N, trivial_ruler_is_perfect N⟩)

def erdos170.answer : ℝ := sorry

/-- The problem is to determine the limit of the sequence $\frac{F(N)}{\sqrt{N}}$ as $N \to \infty$. -/
@[category research open, question value, AMS 5]
lemma erdos170 : Filter.Tendsto (fun N => F N / √N) Filter.atTop (𝓝 erdos170.answer) := by sorry

/-- A known lower bound to the limit by Leech [Le56], which is $1.56\dots$. -/
noncomputable abbrev lower_bound := √(sSup {2 * (1 - Real.sin θ / θ) | θ ≠ 0})
/-- A known upper bound obtained by constructing Wichmann's Rulers [Wi63]. -/
noncomputable abbrev upper_bound := √3

/-- The existence of the limit has been proved by Erdős and Gál [ErGa48].
The lower bound has been proven by Leech [Le56], who refined an argument of Rédei and Rényi.
The upper bound is due to Wichmann [Wi63]. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000001"]
lemma erdos170.existing_bounds :
  ∃ x ∈ Set.Icc lower_bound upper_bound,
    Filter.Tendsto (fun N => F N / √N) Filter.atTop (𝓝 x) := by sorry

/-- The square of the limit is at most $2.4367766383$. Martini [Ma26, `Packed.numerical`] proved
in Lean that every limit of $F(N)/\sqrt{N}$ satisfies this bound. The existence of the limit and the
lower bound are from `erdos170.existing_bounds`. An anonymous preprint [An26] was the first to
improve Wichmann's bound $\sqrt{3}$. Eriksson [Er26] then proved in Lean that the square is at most
$\frac{73}{25}$, and later that it is at most $\frac{39}{16}$. -/
@[category research solved, AMS 5]
lemma erdos170.variants.improved_upper_bound :
    ∃ x ∈ Set.Icc lower_bound √2.4367766383,
      Filter.Tendsto (fun N => F N / √N) Filter.atTop (𝓝 x) := by
  sorry

end Erdos170
