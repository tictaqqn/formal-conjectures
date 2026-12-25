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
# Written on the Wall II - Conjecture 204

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture204

open SimpleGraph

/-- The bipartite graph with parts $\{0, 1, 2\}$ and $\{3, \dots, 7\}$ refuting Conjecture 204. -/
abbrev counterexample : SimpleGraph (Fin 8) :=
  fromRel fun u v ↦ u < 3 ∧ 3 ≤ v ∧ u.val + v.val ≠ 7

/--
WOWII [Conjecture 204](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that a simple connected graph $G$ on $n > 1$ vertices has a Hamiltonian path if
$$\mathrm{circ}_{\mathrm{ind}}(G) \ge 2 + \mathrm{median}(\overline{G}),$$
where $\mathrm{circ}_{\mathrm{ind}}(G)$ is the number of vertices of a largest induced cycle and
$\mathrm{median}(\overline{G})$ is the median of the degree sequence of the complement.

The claim is false. Take the bipartite graph with parts $\{a, b, c\}$ and $\{x_1, \dots, x_5\}$,
where $x_1$ and $x_2$ are adjacent to $a$, $b$ and $c$, and $x_3$, $x_4$, $x_5$ are adjacent to
$\{a, b\}$, $\{a, c\}$, $\{b, c\}$ ($8$ vertices). The parts differ in size by $2$, so there is no
Hamiltonian path. The cycle $a x_3 b x_5 c x_4$ is induced, and the median degree of the complement
is $4$.
-/
@[category research solved, AMS 5]
theorem conjecture204 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      let d := degreeSequence Gᶜ
      let n := Fintype.card α
      let median : ℝ :=
        if Odd n then d.getD (n / 2) 0 else (d.getD (n / 2 - 1) 0 + d.getD (n / 2) 0) / 2
      2 + median ≤ (sSup {k | 3 ≤ k ∧ (cycleGraph k).IsIndContained G} : ℕ) →
        ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  have hd : degreeSequence counterexampleᶜ = [3, 3, 3, 4, 4, 5, 5, 5] := by
    rw [degreeSequence, show Finset.univ.val.map (fun v : Fin 8 ↦ counterexampleᶜ.degree v) =
      ↑[3, 3, 3, 4, 4, 5, 5, 5] by decide +kernel, Multiset.coe_sort,
      List.mergeSort_eq_self _ (by simp)]
  have hcirc : 6 ≤ sSup {k | 3 ≤ k ∧ (cycleGraph k).IsIndContained counterexample} :=
    le_csSup ⟨8, fun k ⟨_, ⟨f⟩⟩ ↦ by simpa using Fintype.card_le_of_injective f f.injective⟩
      ⟨by simp, ⟨⟨⟨![0, 5, 1, 7, 2, 6], by decide⟩, by decide +kernel⟩⟩⟩
  intro h
  obtain ⟨a, b, p, hp⟩ := h (Fin 8) counterexample (by decide +kernel) (by simp) (by
    refine le_trans ?_ (Nat.ofNat_le_cast.2 hcirc)
    norm_num [hd, show ¬ Odd 8 by decide])
  have hl : p.length = 7 := hp.length_eq
  -- Each of the four disjoint edges `2j, 2j + 1` of the path meets the part `{0, 1, 2}`.
  have hcov : ∀ u v, counterexample.Adj u v → u < 3 ∨ v < 3 := by decide +kernel
  have hj (j : Fin 4) : ∃ i, i / 2 = j.val ∧ p.getVert i < 3 :=
    (hcov _ _ (p.adj_getVert_succ (i := 2 * j) (by omega))).elim
      (fun h ↦ ⟨_, by omega, h⟩) fun h ↦ ⟨_, by omega, h⟩
  choose f hf hf' using hj
  refine absurd (Finset.card_le_card_of_injOn (s := Finset.univ) (t := Finset.Iio (3 : Fin 8))
    (fun j ↦ p.getVert (f j)) (by simpa using hf') fun i _ j _ hij ↦ ?_) (by decide)
  have := hp.isPath.getVert_injOn (by simp; grind) (by simp; grind) hij
  grind

end WrittenOnTheWallII.GraphConjecture204
