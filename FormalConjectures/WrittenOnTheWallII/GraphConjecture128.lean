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
# Written on the Wall II - Conjecture 128

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture128

open SimpleGraph

/-- The double star with two adjacent centres and two leaves at each centre. -/
abbrev doubleStar : SimpleGraph (Fin 6) :=
  fromEdgeSet {s(0, 1), s(0, 2), s(0, 3), s(1, 4), s(1, 5)}

/--
WOWII [Conjecture 128](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a connected bipartite graph $G$ with sides $X$ and $Y$, $|X| \le |Y|$,
$$\mu(G) \ge \min\{\mathrm{freq}(\delta(G)), \mathrm{freq}(\sigma(G)), \Delta(Y)\},$$
where $\mu(G)$ is the matching number, $\mathrm{freq}(k)$ is the number of vertices of degree $k$,
$\delta(G)$ and $\sigma(G)$ are the smallest and second smallest entries of the degree sequence,
and $\Delta(Y)$ is the largest degree of a vertex of $Y$.

The claim is false. Take the double star with two adjacent centres and two leaves at each centre
($6$ vertices). Both sides have $3$ vertices and contain a centre, so $\Delta(Y) = 3$ for either
choice of $X$. Here $\mu = 2$, while four vertices have degree $1 = \delta = \sigma$, so the right
side is $3$.
-/
@[category research solved, AMS 5]
theorem conjecture128 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      (X : Finset α), G.Connected → (∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) →
      (∀ u ∉ X, ∀ v ∉ X, ¬ G.Adj u v) → X.card ≤ Xᶜ.card →
      let d := degreeSequence G
      let freq : ℕ → ℕ := fun k => (Finset.univ.filter fun v => G.degree v = k).card
      ((min (min (freq (d.getD 0 0)) (freq (d.getD 1 0))) (Xᶜ.sup fun v => G.degree v) : ℕ) : ℝ) ≤
        G.matchingNumber := by
  have hd : degreeSequence doubleStar = [1, 1, 1, 1, 3, 3] := by
    rw [degreeSequence, show Finset.univ.val.map (fun v : Fin 6 ↦ doubleStar.degree v) =
      ↑[1, 1, 1, 1, 3, 3] by decide +kernel, Multiset.coe_sort, List.mergeSort_eq_self _ (by simp)]
  -- Every edge contains `0` or `1`, and a matching has at most one edge at each vertex.
  have hE : ∀ e ∈ doubleStar.edgeSet, ∃ i : Fin 2, i.castLE (by simp) ∈ e := by decide +kernel
  choose! f hf using hE
  have hm : doubleStar.matchingNumber ≤ 2 := by
    classical
    refine csSup_le (Set.Nonempty.image _ ⟨⊥, by simp [Subgraph.IsMatching]⟩) ?_
    rintro _ ⟨M, hM, rfl⟩
    refine Nat.cast_le_ofNat.2 (Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin 2)))
      f (by simp) fun e he e' he' h ↦ ?_)
    rw [Finset.mem_coe, Set.mem_toFinset] at he he'
    obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.1 (hf e (M.edgeSet_subset he))
    obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.1 (h ▸ hf e' (M.edgeSet_subset he'))
    rw [hy] at he
    rw [hz] at he'
    rw [hy, hz, hM.eq_of_adj_left (Subgraph.mem_edgeSet.1 he) (Subgraph.mem_edgeSet.1 he')]
  intro h
  have h₀ := (h (Fin 6) doubleStar {0, 4, 5} (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide)).trans hm
  rw [hd, Nat.cast_le_ofNat] at h₀
  revert h₀
  decide +kernel

end WrittenOnTheWallII.GraphConjecture128
