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
# Written on the Wall II - Conjecture 26

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 13 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture26

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 26](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$b(G) \ge \left\lceil 1 + \mathrm{dd}(G)^{1/4} \right\rceil,$$
where $b(G)$ is the order of a largest induced bipartite subgraph and $\mathrm{dd}(G)$ is the number
of distinct vertex degrees. The statement assumes two vertices, since $K_1$ gives $1 \ge 2$.

The claim is false. Take two cliques, on $A = \{0, \dots, 81\}$ and on $\{82, \dots, 162\}$, and
join $i \in A$ to $82 + j$ exactly when $j < i$. The vertex $i \in A$ has degree $81 + i$ and the
vertex $82 + j$ has degree $161 - j$, so $\mathrm{dd} = 82$ and the right side is
$\lceil 1 + 82^{1/4} \rceil = 5$. An induced bipartite subgraph has at most two vertices in each
clique, so $b = 4$.
-/
@[category research solved, AMS 5]
theorem conjecture26 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      ⌈1 + ((Finset.univ.image fun v => G.degree v).card : ℝ) ^ (1 / 4 : ℝ)⌉ ≤
        (G.largestInducedBipartiteSubgraphSize : ℤ) := by
  -- The vertices `0, …, 81` and `82, …, 162` form two cliques.
  let G : SimpleGraph (Fin 163) := fromRel fun u v ↦
    (u.val < 82 ↔ v.val < 82) ∨ u.val < 82 ∧ 82 ≤ v.val ∧ v.val < 82 + u.val
  let _ : DecidableRel G.Adj := fun _ _ ↦ instDecidableAnd
  have hconn : G.Connected := by
    have h (v) : G.Reachable 81 v := by
      by_cases hv : 81 = v
      · exact hv ▸ .rfl
      · exact Adj.reachable ⟨hv, by grind⟩
    exact ⟨fun u v ↦ (h u).symm.trans (h v)⟩
  have hdd : (Finset.univ.image fun v ↦ G.degree v).card = 82 := by decide +kernel
  -- An induced bipartite subgraph has at most one vertex of each clique and colour.
  have hb : G.largestInducedBipartiteSubgraphSize ≤ 4 := by
    refine csSup_le' ?_
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨c, hc⟩ := (induce_isBipartite_iff_exists_coloring G s).1 hs
    refine Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Prop × Fin 2)))
      (fun v ↦ (v.val < 82, c v)) (by simp) fun u hu v hv huv ↦ ?_
    obtain ⟨h, h'⟩ := Prod.ext_iff.1 huv
    exact by_contra fun hne ↦ hc u hu v hv ⟨hne, .inl (.inl (iff_of_eq h))⟩ h'
  intro h
  have h₀ := (h (Fin 163) G hconn).trans (Int.ofNat_le.2 hb)
  rw [hdd, Int.ceil_le] at h₀
  have h₁ : ((3 : ℝ) ^ 4) ^ (1 / 4 : ℝ) < 82 ^ (1 / 4 : ℝ) := by gcongr; norm_num
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h₁
  norm_num at h₀ h₁
  linarith

end WrittenOnTheWallII.GraphConjecture26
