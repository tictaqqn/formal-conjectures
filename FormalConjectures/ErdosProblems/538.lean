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

/-!
# Erdős Problem 538

*References:*
- [erdosproblems.com/538](https://www.erdosproblems.com/538)
- [He26] Henriksson, Adam, *A solution to the asymptotic form of Erdős problem 538* (2026).
  [doi:10.5281/zenodo.25267794](https://doi.org/10.5281/zenodo.25267794). The
  [Lean proof](https://github.com/adkn-ox/erdos-538-lean/blob/e78f2e42d9a026aa8d9ee03c2d2551beda42c7e6/Solution.lean#L27)
  extends a formalization by Christopher Hamilton.
-/

@[expose] public section

open Asymptotics Filter

namespace Erdos538

open scoped Classical in
/-- The representations `m = p * a` with `p` prime and `a ∈ A`. -/
def representations (A : Finset ℕ) (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (m + 1) ×ˢ A).filter (fun pa => Nat.Prime pa.1 ∧ m = pa.1 * pa.2)

/-- `A ⊆ {1, …, N}` and every `m` has at most `r` representations `m = p a`. -/
def Admissible (r N : ℕ) (A : Finset ℕ) : Prop :=
  (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧ ∀ m : ℕ, (representations A m).card ≤ r

/-- The reciprocal sum `∑_{n ∈ A} 1/n` of the problem. -/
def reciprocalMass (A : Finset ℕ) : ℚ := ∑ a ∈ A, (1 : ℚ) / a

/-- The largest reciprocal sum `∑_{n ∈ A} 1/n` over admissible `A ⊆ {1, …, N}`. -/
noncomputable def maxMass (r N : ℕ) : ℝ :=
  sSup ((fun A => (reciprocalMass A : ℝ)) '' {A : Finset ℕ | Admissible r N A})

def erdos_538.answer : ℕ → ℕ → ℝ := sorry

/--
Let $r\geq 2$ and suppose that $A\subseteq\{1,\ldots,N\}$ is such that, for any
$m$, there are at most $r$ solutions to $m=pa$ where $p$ is prime and $a\in A$.
Give the best possible upper bound for $\sum_{n\in A}\frac{1}{n}$.

Erdős observed that $\sum_{n\in A}\frac{1}{n}\ll r\frac{\log N}{\log\log N}$, and the
order `Θ_r(log N / loglog N)` is known (see `erdos_538.matching_order`). The best possible
upper bound is the asymptotic size of the largest reciprocal sum `maxMass r N` over
admissible `A`. We read the question as asking for an explicit function. Henriksson [He26]
expressed the asymptotic size through extremal numbers of hypergraphs that are not known in
general (see `erdos_538.variants.asymptotic_formula` and Erdős Problem 1157).
-/
@[category research open, question value, AMS 11]
theorem erdos_538 :
    ∀ r : ℕ, 2 ≤ r → maxMass r ~[atTop] erdos_538.answer r := by
  sorry

/-- The largest proportion $d_{r,j}(m)$ of the $j$-element subsets of an $m$-element set that can be
chosen such that every $(j+1)$-element subset contains at most $r$ of them. -/
noncomputable def maxDensity (r j m : ℕ) : ℝ :=
  Hypergraph.configurationExtremalNumber m j (j + 1) (r + 1) / m.choose j

/-- A $j$-element set has only one $j$-element subset. So the coefficients of order $0$ and $1$ in
`erdos_538.variants.asymptotic_formula` are $1$. -/
@[category test, AMS 5]
theorem maxDensity_self (r j : ℕ) : maxDensity r j j = 1 := by
  have hH : ¬ ((Finset.univ : Finset (Fin j)).powersetCard j).ContainsSubgraph (j + 1) (r + 1) := by
    rintro ⟨S, hS, -⟩
    simpa [hS] using S.card_le_univ
  have h : Hypergraph.configurationExtremalNumber j j (j + 1) (r + 1) = 1 := by
    unfold Hypergraph.configurationExtremalNumber Hypergraph.extremalNumber
    refine le_antisymm (Finset.sup_le fun H hH ↦ ?_) ?_
    · simp only [Finset.mem_filter, Finset.mem_powerset] at hH
      simpa using Finset.card_le_card hH.1
    · calc 1 = ((Finset.univ : Finset (Fin j)).powersetCard j).card := by simp
        _ ≤ _ := Finset.le_sup (f := Finset.card) (by simp [hH])
  simp [maxDensity, h]

/--
Henriksson [He26, Theorem 1] proved that, for every fixed $r \geq 2$, the largest reciprocal sum
`maxMass r N` is asymptotically equal to
$$\sum_{j \geq 0} d_{r,j}(j^3) \frac{(\log\log N)^j}{j!}$$
as $N \to \infty$. Here $d_{r,j}(m)$ is the largest proportion of the $j$-element subsets of an
$m$-element set that can be chosen such that every $(j+1)$-element subset contains at most $r$ of
them. For fixed $r$ it is open whether `maxMass r N` is asymptotically equal to a constant multiple
of $\frac{\log N}{\log\log N}$ [He26].
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000131"]
theorem erdos_538.variants.asymptotic_formula :
    ∀ r : ℕ, 2 ≤ r → maxMass r ~[atTop] fun N ↦
      ∑' j : ℕ, maxDensity r j (j ^ 3) * Real.log (Real.log N) ^ j / j.factorial := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
The reciprocal sum has matching order `Θ_r(log N / loglog N)`: an explicit
upper bound for every admissible `A`, together with a witnessing construction
achieving the same order. This pins the order (up to the one iterated-logarithm
factor) but not the best possible upper bound asked for in `erdos_538`.
-/
@[category research solved, AMS 11, formal_proof using lean4 at "https://github.com/williamjblair/lean-proofs/blob/4f915a323443bfb1709a6805a013812016dca88a/starfleet/erdos-538/Research/FinalMatchingOrder.lean"]
theorem erdos_538.matching_order (r N : ℕ) (hr : 2 ≤ r) (hN : 2 ≤ N) :
    (∀ A : Finset ℕ, Admissible r N A →
      Real.log (Real.log (N + 1)) * (reciprocalMass A : ℝ) ≤
        2 * r * (1 + Real.log (N * N))) ∧
    (∃ A : Finset ℕ, Admissible r N A ∧
      Real.log (N + 1) ≤
        4 + (8192 * (Nat.log 2 (Nat.log 2 N) + 1) : ℝ) * (reciprocalMass A : ℝ)) := by
  sorry

end Erdos538
