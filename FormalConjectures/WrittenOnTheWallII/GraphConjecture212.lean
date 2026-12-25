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
# Written on the Wall II - Conjecture 212

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 13 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture212

open SimpleGraph

/-- The counterexample to Conjecture 212, given by the larger neighbours of each vertex. -/
abbrev counterexample : SimpleGraph (Fin 11) := fromRel fun u v ↦
  v ∈ ![{5, 6, 7, 8, 9, 10}, {6, 7}, {9, 10}, {9, 10}, {9, 10}, {8}, {7, 8, 9, 10}, {8, 9, 10},
    {9, 10}, (∅ : Finset (Fin 11)), ∅] u

/--
WOWII [Conjecture 212](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that a simple connected graph $G$ on $n > 1$ vertices has a Hamiltonian path if
$$2 \bigl(\mathrm{median}(\overline{G}) - 1\bigr) \le |N(A) \setminus A|,$$
where $\mathrm{median}(\overline{G})$ is the median of the degree sequence of the complement
$\overline{G}$ (the mean of the two middle entries when $n$ is even), $A$ is the set of vertices of
minimum degree, and $N(A)$ is the set of vertices adjacent to a vertex of $A$.

The claim is false. Take the vertices $0, \dots, 10$ and the edges $0\text{-}5$, $0\text{-}6$,
$0\text{-}7$, $0\text{-}8$, $0\text{-}9$, $0\text{-}10$, $1\text{-}6$, $1\text{-}7$, $2\text{-}9$,
$2\text{-}10$, $3\text{-}9$, $3\text{-}10$, $4\text{-}9$, $4\text{-}10$, $5\text{-}8$, $6\text{-}7$,
$6\text{-}8$, $6\text{-}9$, $6\text{-}10$, $7\text{-}8$, $7\text{-}9$, $7\text{-}10$, $8\text{-}9$,
$8\text{-}10$. Removing $9$ and $10$ leaves four components, three of them the single vertices $2$,
$3$ and $4$, so there is no Hamiltonian path. The complement has median degree $4$, and
$A = \{1, \dots, 5\}$ with $N(A) \setminus A = \{0, 6, 7, 8, 9, 10\}$, so the condition reads
$6 \le 6$.
-/
@[category research solved, AMS 5]
theorem conjecture212 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      let d := degreeSequence Gᶜ
      let n := Fintype.card α
      let median : ℝ :=
        if Odd n then d.getD (n / 2) 0 else (d.getD (n / 2 - 1) 0 + d.getD (n / 2) 0) / 2
      let A := Finset.univ.filter fun v => G.degree v = G.minDegree
      let NA := Finset.univ.filter fun v => ∃ u ∈ A, G.Adj u v
      2 * (median - 1) ≤ (NA \ A).card →
        ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  have hd : degreeSequence counterexampleᶜ = [3, 3, 4, 4, 4, 4, 8, 8, 8, 8, 8] := by
    rw [degreeSequence, show Finset.univ.val.map (fun v : Fin 11 ↦ counterexampleᶜ.degree v) =
      ↑[3, 3, 4, 4, 4, 4, 8, 8, 8, 8, 8] by decide +kernel, Multiset.coe_sort,
      List.mergeSort_eq_self _ (by simp)]
  let A := Finset.univ.filter fun v ↦ counterexample.degree v = counterexample.minDegree
  have hNA : ((Finset.univ.filter fun v ↦ ∃ u ∈ A, counterexample.Adj u v) \ A).card = 6 := by
    decide +kernel
  intro h
  obtain ⟨a, b, p, hp⟩ := h (Fin 11) counterexample (by decide +kernel) (by simp) (by
    refine le_of_le_of_eq ?_ (congrArg (Nat.cast (R := ℝ)) hNA.symm)
    norm_num [hd, show Odd 11 by decide])
  have hl : p.length = 10 := hp.length_eq
  choose f hf hle using fun v ↦ Walk.mem_support_iff_exists_getVert.1 (hp.mem_support v)
  rw [hl] at hle
  have hinj {v i} (hi : i ≤ 10) (h : p.getVert i = v) : i = f v :=
    hp.isPath.getVert_injOn (hl ▸ hi) (hl ▸ hle v) (h.trans (hf v).symm)
  -- On the path, the neighbours of `2`, `3` and `4` are among `9` and `10`.
  have hS : ∀ u ∈ ({2, 3, 4} : Finset (Fin 11)), ∀ v, counterexample.Adj u v → v = 9 ∨ v = 10 := by
    decide +kernel
  have key : ∀ u ∈ ({2, 3, 4} : Finset (Fin 11)), f u ≤ 10 ∧
      (f u < 10 → f u + 1 = f 9 ∨ f u + 1 = f 10) ∧
      (0 < f u → f u - 1 = f 9 ∨ f u - 1 = f 10) := by
    refine fun u hu ↦ ⟨hle u, fun h ↦ ?_, fun h ↦ ?_⟩
    · have := p.adj_getVert_succ (hl ▸ h)
      rw [hf] at this
      exact (hS u hu _ this).imp (hinj h) (hinj h)
    · have := p.adj_getVert_succ (i := f u - 1) (by grind)
      rw [Nat.sub_add_cancel h, hf] at this
      exact (hS u hu _ this.symm).imp (hinj (by grind)) (hinj (by grind))
  have hne : f 2 ≠ f 3 ∧ f 2 ≠ f 4 ∧ f 3 ≠ f 4 := by
    simp [(Function.LeftInverse.injective hf).eq_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at key
  omega

end WrittenOnTheWallII.GraphConjecture212
