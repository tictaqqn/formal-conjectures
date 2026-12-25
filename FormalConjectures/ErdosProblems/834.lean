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
# Erdős Problem 834

*References:*
- [erdosproblems.com/834](https://www.erdosproblems.com/834)
- [Li25] R. Li, On an Erdős-Lovász problem: $3$-critical $3$-graphs of minimum degree $7$.
  arXiv:2512.24850 (2025).
-/

@[expose] public section

namespace Erdos834

open Filter Asymptotics

/--
Does there exist a $3$-critical $3$-uniform hypergraph in which every vertex has degree
$\geq 7$, where criticality means that the transversal number is $3$ and deleting any edge
reduces it to $2$?

In the first formulation, the transversal notion of criticality, Li [Li25] proves that a
$3$-critical $3$-uniform hypergraph must have a vertex of degree $\leq 6$.
-/
@[category research solved, question, AMS 5]
theorem erdos_834.parts.i :
    ¬ ∃ (n : ℕ) (H : Finset (Finset (Fin n))),
    H.IsUniform 3 ∧ (H : Set (Finset (Fin n))).HasFiniteTransversal 3 ∧
      ¬ (H : Set (Finset (Fin n))).HasFiniteTransversal 2 ∧
      (∀ e ∈ H, (H.erase e : Set (Finset (Fin n))).HasFiniteTransversal 2) ∧
      ∀ v : Fin n, 7 ≤ H.hypergraphDegree v := by
  rintro ⟨n, H, hU, -, h2, hc, hd⟩
  simp only [Set.HasFiniteTransversal, Finset.mem_coe, Finset.mem_erase, not_exists, not_and,
    not_forall] at h2 hc
  -- `T e` is a set of at most two vertices that meets every edge except `e`.
  choose! T hT2 hT using hc
  have hTe : ∀ e ∈ H, ∀ v ∈ T e, v ∉ e := by
    intro e he v hv hve
    obtain ⟨f, hf, h⟩ := h2 (T e) (hT2 e he)
    by_cases hfe : f = e
    · exact h v hv (hfe ▸ hve)
    · obtain ⟨w, hw, hwf⟩ := hT e he f ⟨hfe, hf⟩
      exact h w hw hwf
  have hS (x : Fin n) : (H.filter (x ∈ T ·)).card ≤ 4 := by
    obtain h | ⟨f, hf⟩ := (H.filter (x ∈ T ·)).eq_empty_or_nonempty
    · simp [h]
    have : ((H.filter (x ∈ T ·)).erase f).card ≤ (f.image fun w ↦ ({x, w} : Finset _)).card := by
      refine Finset.card_le_card_of_injOn T (fun g hg ↦ ?_) fun g hg g' hg' h ↦ ?_
      · obtain ⟨w, hw, hwf⟩ := hT g (by grind) f (by grind)
        have hxw : x ≠ w := by grind
        exact Finset.mem_image.2 ⟨w, hwf, Finset.eq_of_subset_of_card_le (by grind) (by grind)⟩
      · by_contra hne
        obtain ⟨w, hw, hwg⟩ := hT g' (by grind) g (by grind)
        grind
    have := this.trans Finset.card_image_le
    grind [Finset.IsUniform]
  obtain ⟨e, he, -⟩ := h2 ∅ (by simp)
  have h13 : (H.erase e).card ≤ e.card * 4 := by
    refine (Finset.card_le_card fun f hf ↦ ?_).trans
      (Finset.card_biUnion_le_card_mul e (fun x ↦ H.filter (x ∈ T ·)) 4 fun x _ ↦ hS x)
    grind
  rw [Finset.card_erase_of_mem he, hU e he] at h13
  have h7 := Finset.le_sum_card hd
  rw [Finset.sum_congr rfl hU, Finset.sum_const, Fintype.card_fin, smul_eq_mul] at h7
  have hn : H.card ≤ n.choose 3 := by
    simpa using Finset.card_le_card (fun f hf ↦ Finset.mem_powersetCard_univ.2 (hU f hf))
  have : 0 < H.card := Finset.card_pos.2 ⟨e, he⟩
  have : n ≤ 5 := by omega
  interval_cases n <;> simp only [Nat.choose] at hn <;> omega

/--
Does there exist a $3$-critical $3$-uniform hypergraph with minimum degree at least $7$,
where criticality means that deleting any edge or vertex reduces chromatic number $3$ to $2$?

In the second formulation, the chromatic notion of criticality, Li [Li25] provides an
explicit $3$-critical $3$-uniform hypergraph on $9$ vertices with minimum degree $7$.
-/
@[category research solved, question, AMS 5]
theorem erdos_834.parts.ii :
    ∃ (n : ℕ) (H : Finset (Finset (Fin n))),
    H.IsUniform 3 ∧ H.HasHypergraphChromaticNumber 3 ∧
      (∀ e ∈ H, (H.erase e).HypergraphColorable 2) ∧
      (∀ v : Fin n, (H.filter (fun e ↦ v ∉ e)).HypergraphColorable 2) ∧
      ∀ v : Fin n, 7 ≤ H.hypergraphDegree v := by
  sorry

end Erdos834
