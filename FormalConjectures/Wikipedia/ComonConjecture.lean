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
# Comon's conjecture

The *rank* of a tensor $T \in (\mathbb{C}^n)^{\otimes d}$ is the least number of decomposable
tensors $v_1 \otimes \cdots \otimes v_d$ with sum $T$. If $T$ is symmetric, its *symmetric rank* is
the least number of terms in an expression $T = \sum_j c_j v_j^{\otimes d}$. The *border rank* of
$T$ is the least $r$ such that $T$ is a limit of tensors of rank at most $r$. The *symmetric border
rank* is defined in the same way from the symmetric rank.

Comon's conjecture says that the rank and the symmetric rank of a symmetric tensor are equal. This
is true for $d = 2$ and false in general. The analogous statement for border rank is called *border
Comon's conjecture* in [MV26]. It is open for $d \geq 3$.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Comon%27s_conjecture)
- [CGLM08] P. Comon, G. Golub, L.-H. Lim, B. Mourrain, *Symmetric tensors and symmetric tensor
  rank*, SIAM J. Matrix Anal. Appl. 30 (2008), 1254–1279, https://doi.org/10.1137/060661569
  ([arXiv:0802.1681](https://arxiv.org/abs/0802.1681))
- [MV26] T. Mańdziuk, E. Ventura, *Symmetrization maps and minimal border rank Comon's
  conjecture*, Selecta Math. (N.S.) 32 (2026), 86, https://doi.org/10.1007/s00029-026-01182-6
  ([arXiv:2411.05721v2](https://arxiv.org/abs/2411.05721v2))
- [Shi18] Y. Shitov, *A counterexample to Comon's conjecture*, SIAM J. Appl. Algebra Geom. 2
  (2018), 428–443, https://doi.org/10.1137/17M1131970
  ([arXiv:1705.08740](https://arxiv.org/abs/1705.08740))
- [Dra24] J. Draisma, *Erratum: A counterexample to Comon's conjecture*, SIAM J. Appl. Algebra
  Geom. 8 (2024), 225, https://doi.org/10.1137/23M1623781
- [Lov26] B. Lovitz, *A 27 × 27 × 27 counterexample to Comon's conjecture*, preprint (2026),
  [arXiv:2609.28292](https://arxiv.org/abs/2609.28292)

Theorem numbers in [CGLM08] and [MV26] are those of the arXiv versions.
-/

@[expose] public section

namespace ComonConjecture

variable {d n : ℕ}

/-! ## Definitions -/

/-- The tensors of order $d$ on $\mathbb{C}^n$, that is, the elements of
$(\mathbb{C}^n)^{\otimes d}$, given by their coordinates in the standard basis. -/
abbrev Tensor (d n : ℕ) : Type := (Fin d → Fin n) → ℂ

/-- The decomposable tensor $v_1 \otimes \cdots \otimes v_d$. -/
def decomposable (v : Fin d → Fin n → ℂ) : Tensor d n := fun i ↦ ∏ k, v k (i k)

/-- The symmetric decomposable tensor $v^{\otimes d}$. -/
def tensorPower (d : ℕ) (v : Fin n → ℂ) : Tensor d n := decomposable fun _ ↦ v

/-- A tensor is symmetric if it is invariant under permutations of its `d` factors. -/
def IsSymmetric (T : Tensor d n) : Prop := ∀ (σ : Equiv.Perm (Fin d)) i, T (i ∘ σ) = T i

/-- The rank of `T`: the least `r` such that `T` is a sum of `r` decomposable tensors. -/
noncomputable def rank (T : Tensor d n) : ℕ∞ :=
  ⨅ r ∈ {r : ℕ | ∃ v : Fin r → Fin d → Fin n → ℂ, T = ∑ j, decomposable (v j)}, (r : ℕ∞)

/-- The symmetric rank of `T`: the least `r` such that $T = \sum_{j=1}^r c_j v_j^{\otimes d}$ for
some scalars $c_j$ and vectors $v_j$. It is `⊤` if `T` is not symmetric. -/
noncomputable def symmetricRank (T : Tensor d n) : ℕ∞ :=
  ⨅ r ∈ {r : ℕ | ∃ (c : Fin r → ℂ) (v : Fin r → Fin n → ℂ), T = ∑ j, c j • tensorPower d (v j)},
    (r : ℕ∞)

/-- The border rank of `T`: the least `r` such that `T` is a limit of tensors of rank at most `r`.
Over $\mathbb{C}$ the Euclidean closure used here agrees with the Zariski closure
[CGLM08, Section 6]. So this is the definition by secant varieties in [MV26, Definition 2.3]. -/
noncomputable def borderRank (T : Tensor d n) : ℕ∞ :=
  ⨅ r ∈ {r : ℕ | T ∈ closure {S | rank S ≤ r}}, (r : ℕ∞)

/-- The symmetric border rank of `T`: the least `r` such that `T` is a limit of tensors of symmetric
rank at most `r` [MV26, Definition 2.8]. -/
noncomputable def symmetricBorderRank (T : Tensor d n) : ℕ∞ :=
  ⨅ r ∈ {r : ℕ | T ∈ closure {S | symmetricRank S ≤ r}}, (r : ℕ∞)

/-- A tensor is concise if, for each of its `d` factors, the contraction map
$(\mathbb{C}^n)^* \to (\mathbb{C}^n)^{\otimes (d-1)}$ is injective. In coordinates, its `n` slices
`i ↦ T (Function.update i k a)` along each factor `k` are linearly independent. For a symmetric
tensor the `d` maps agree, and this is [MV26, Definition 2.9]. -/
def IsConcise (T : Tensor d n) : Prop :=
  ∀ k, LinearIndependent ℂ fun (a : Fin n) (i : Fin d → Fin n) ↦ T (Function.update i k a)

/-! ## The conjecture and its variants -/

/--
**Border Comon's conjecture.** The border rank and the symmetric border rank of a symmetric tensor
$T \in (\mathbb{C}^n)^{\otimes d}$ are equal for every $d \geq 3$ [MV26, abstract and Section 1].
The inequality $\leq$ always holds, see `borderRank_le_symmetricBorderRank`.
-/
@[category research open, AMS 14 15]
theorem border_comon_conjecture (hd : 3 ≤ d) (T : Tensor d n) (hT : IsSymmetric T) :
    borderRank T = symmetricBorderRank T := by
  sorry

/--
**Border Comon's conjecture for minimal border rank** [MV26, Conjecture 1.1]. A concise tensor in
$(\mathbb{C}^n)^{\otimes d}$ has border rank at least $n$, see `IsConcise.le_borderRank`. If a
concise symmetric tensor has border rank exactly $n$, then its symmetric border rank is also $n$.
-/
@[category research open, AMS 14 15]
theorem border_comon_conjecture.variants.minimal_border_rank (hd : 3 ≤ d) (T : Tensor d n)
    (hT : IsSymmetric T) (hc : IsConcise T) (h : borderRank T = n) :
    symmetricBorderRank T = n := by
  sorry

/-- The conjecture for minimal border rank holds if $n \leq d + 1$ [MV26, Corollary 5.4]. -/
@[category research solved, AMS 14 15]
theorem border_comon_conjecture.variants.minimal_border_rank_of_le (hd : 3 ≤ d) (hn : n ≤ d + 1)
    (T : Tensor d n) (hT : IsSymmetric T) (hc : IsConcise T) (h : borderRank T = n) :
    symmetricBorderRank T = n := by
  sorry

/--
**Comon's conjecture**, the same statement for the rank and the symmetric rank, is false. Lovitz
[Lov26, Theorem 1.1] constructed a symmetric tensor in $(\mathbb{C}^{27})^{\otimes 3}$ of rank $55$
and symmetric rank $56$. Shitov [Shi18] had proposed a counterexample in
$(\mathbb{C}^{800})^{\otimes 3}$, but its published proof contains an error [Dra24].
-/
@[category research solved, AMS 14 15]
theorem border_comon_conjecture.variants.rank :
    ¬ ∀ {d n : ℕ} (T : Tensor d n), 3 ≤ d → IsSymmetric T → rank T = symmetricRank T := by
  sorry

/-! ## Basic properties of the four ranks -/

/-- The least element of an upward closed set of natural numbers is at most `r` if and only if `r`
belongs to the set. -/
@[category API, AMS 15]
theorem iInf_natCast_le_iff {s : Set ℕ} (hs : IsUpperSet s) {r : ℕ} :
    ⨅ k ∈ s, (k : ℕ∞) ≤ r ↔ r ∈ s := by
  refine ⟨fun h ↦ ?_, fun h ↦ iInf₂_le r h⟩
  by_contra hr
  have h' : ((r + 1 : ℕ) : ℕ∞) ≤ ⨅ k ∈ s, (k : ℕ∞) :=
    le_iInf₂ fun k hk ↦ Nat.cast_le.2 (Nat.lt_of_not_le fun hkr ↦ hr (hs hkr hk))
  exact absurd (Nat.cast_le.1 (h'.trans h)) (by omega)

/-- A tensor of positive order has rank at most `r` if and only if it is a sum of `r` decomposable
tensors. -/
@[category API, AMS 15]
theorem rank_le_iff (hd : 0 < d) {T : Tensor d n} {r : ℕ} :
    rank T ≤ r ↔ ∃ v : Fin r → Fin d → Fin n → ℂ, T = ∑ j, decomposable (v j) := by
  refine iInf_natCast_le_iff fun r s hrs ↦ ?_
  rintro ⟨v, rfl⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hrs
  have h0 : decomposable (0 : Fin d → Fin n → ℂ) = 0 := by
    ext i
    simp [decomposable, hd.ne']
  exact ⟨Fin.append v 0, by simp [Fin.sum_univ_add, h0]⟩

/-- A tensor has symmetric rank at most `r` if and only if it is a linear combination of `r`
symmetric decomposable tensors. -/
@[category API, AMS 15]
theorem symmetricRank_le_iff {T : Tensor d n} {r : ℕ} :
    symmetricRank T ≤ r ↔
      ∃ (c : Fin r → ℂ) (v : Fin r → Fin n → ℂ), T = ∑ j, c j • tensorPower d (v j) := by
  refine iInf_natCast_le_iff fun r s hrs ↦ ?_
  rintro ⟨c, v, rfl⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hrs
  exact ⟨Fin.append c 0, Fin.append v 0, by simp [Fin.sum_univ_add]⟩

/-- A tensor has border rank at most `r` if and only if it is a limit of tensors of rank at most
`r`. -/
@[category API, AMS 14 15]
theorem borderRank_le_iff {T : Tensor d n} {r : ℕ} :
    borderRank T ≤ r ↔ T ∈ closure {S | rank S ≤ r} := by
  refine iInf_natCast_le_iff fun r s hrs h ↦ ?_
  exact closure_mono (Set.ofPred_subset_ofPred.2 fun _ hS ↦ hS.trans (Nat.cast_le.2 hrs)) h

/-- A tensor has symmetric border rank at most `r` if and only if it is a limit of tensors of
symmetric rank at most `r`. -/
@[category API, AMS 14 15]
theorem symmetricBorderRank_le_iff {T : Tensor d n} {r : ℕ} :
    symmetricBorderRank T ≤ r ↔ T ∈ closure {S | symmetricRank S ≤ r} := by
  refine iInf_natCast_le_iff fun r s hrs h ↦ ?_
  exact closure_mono (Set.ofPred_subset_ofPred.2 fun _ hS ↦ hS.trans (Nat.cast_le.2 hrs)) h

/-- The border rank is at most the rank. -/
@[category API, AMS 14 15]
theorem borderRank_le_rank (hd : 0 < d) (T : Tensor d n) : borderRank T ≤ rank T :=
  le_iInf₂ fun _ hr ↦ borderRank_le_iff.2 (subset_closure ((rank_le_iff hd).2 hr))

/-- The symmetric border rank is at most the symmetric rank. -/
@[category API, AMS 14 15]
theorem symmetricBorderRank_le_symmetricRank (T : Tensor d n) :
    symmetricBorderRank T ≤ symmetricRank T :=
  le_iInf₂ fun _ hr ↦ symmetricBorderRank_le_iff.2 (subset_closure (symmetricRank_le_iff.2 hr))

/-- The rank is at most the symmetric rank [CGLM08, (4.3)]. -/
@[category API, AMS 15]
theorem rank_le_symmetricRank (hd : 0 < d) (T : Tensor d n) : rank T ≤ symmetricRank T := by
  refine le_iInf₂ fun r ⟨c, v, hT⟩ ↦ (rank_le_iff hd).2 ?_
  refine ⟨fun j k a ↦ (if k = ⟨0, hd⟩ then c j else 1) * v j a, ?_⟩
  ext i
  simp [hT, tensorPower, decomposable, Finset.prod_mul_distrib, -ite_mul]

/-- The border rank is at most the symmetric border rank. This is the easy inequality in
`border_comon_conjecture`. -/
@[category API, AMS 14 15]
theorem borderRank_le_symmetricBorderRank (hd : 0 < d) (T : Tensor d n) :
    borderRank T ≤ symmetricBorderRank T := by
  refine le_iInf₂ fun r hr ↦ borderRank_le_iff.2 ?_
  exact closure_mono (Set.ofPred_subset_ofPred.2 fun S ↦ (rank_le_symmetricRank hd S).trans) hr

/-- A concise tensor on $\mathbb{C}^n$ has border rank at least $n$ [MV26, Definition 2.9]. -/
@[category API, AMS 14 15]
theorem IsConcise.le_borderRank (hd : 0 < d) {T : Tensor d n} (hT : IsConcise T) :
    n ≤ borderRank T := by
  refine le_iInf₂ fun r hr ↦ Nat.cast_le.2 ?_
  let k : Fin d := ⟨0, hd⟩
  have hopen : IsOpen {S : Tensor d n | LinearIndependent ℂ
      fun (a : Fin n) (i : Fin d → Fin n) ↦ S (Function.update i k a)} :=
    isOpen_setOfPred_linearIndependent.preimage (by fun_prop)
  obtain ⟨S, hS, hSr⟩ := mem_closure_iff.1 hr _ hopen (hT k)
  obtain ⟨v, rfl⟩ := (rank_le_iff hd).1 hSr
  let g : Fin r → Tensor d n := fun j i ↦ ∏ l ∈ Finset.univ.erase k, v j l (i l)
  have hg a : (fun i ↦ (∑ j, decomposable (v j)) (Function.update i k a)) =
      ∑ j, v j k a • g j := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, decomposable, g]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Function.update_self]
    refine congrArg _ (Finset.prod_congr rfl fun l hl ↦ ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  have hle : Submodule.span ℂ (Set.range fun (a : Fin n) (i : Fin d → Fin n) ↦
      (∑ j, decomposable (v j)) (Function.update i k a)) ≤ Submodule.span ℂ (Set.range g) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    simp only [hg]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have h := (Submodule.finrank_mono hle).trans (finrank_range_le_card g)
  rwa [finrank_span_eq_card hS, Fintype.card_fin, Fintype.card_fin] at h

/-! ## Symmetric tensors -/

/-- The tensor $v^{\otimes d}$ is symmetric. -/
@[category test, AMS 15]
theorem isSymmetric_tensorPower (v : Fin n → ℂ) : IsSymmetric (tensorPower d v) := fun σ i ↦
  Equiv.prod_comp σ fun k ↦ v (i k)

/-- The tensor $v^{\otimes d}$ has symmetric rank at most `1`. -/
@[category test, AMS 15]
theorem symmetricRank_tensorPower_le (v : Fin n → ℂ) : symmetricRank (tensorPower d v) ≤ 1 := by
  rw [← Nat.cast_one, symmetricRank_le_iff]
  exact ⟨1, fun _ ↦ v, by simp⟩

/-- The entry of a symmetric tensor at an index depends only on how often each value occurs in the
index. -/
@[category API, AMS 15]
theorem IsSymmetric.apply_eq {T : Tensor d n} (hT : IsSymmetric T) {i j : Fin d → Fin n}
    (h : ∑ k, Finsupp.single (i k) 1 = ∑ k, Finsupp.single (j k) 1) : T i = T j := by
  have hc a : Fintype.card {k // i k = a} = Fintype.card {k // j k = a} := by
    simpa [Finsupp.single_apply, Fintype.card_subtype] using DFunLike.congr_fun h a
  let σ : Equiv.Perm (Fin d) := Equiv.ofFiberEquiv fun a ↦ Fintype.equivOfCardEq (hc a)
  rw [← hT σ j, show j ∘ σ = i from funext fun k ↦ Equiv.ofFiberEquiv_map _ k]

/-- Every symmetric tensor is a linear combination of tensors $v^{\otimes d}$
[CGLM08, Lemma 4.2]. -/
@[category API, AMS 15]
theorem IsSymmetric.mem_span {T : Tensor d n} (hT : IsSymmetric T) :
    T ∈ Submodule.span ℂ (Set.range (tensorPower (n := n) d)) := by
  by_contra hmem
  obtain ⟨φ, hφT, hφ⟩ := Submodule.exists_le_ker_of_notMem hmem
  let m : (Fin d → Fin n) → Fin n →₀ ℕ := fun i ↦ ∑ k, Finsupp.single (i k) 1
  let f : (Fin d → Fin n) → ℂ := fun i ↦ φ fun j ↦ if i = j then 1 else 0
  have hp : ∑ i, MvPolynomial.monomial (m i) (f i) = 0 := MvPolynomial.funext fun v ↦ by
    have h := hφ (Submodule.subset_span ⟨v, rfl⟩)
    rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at h
    simpa [m, MvPolynomial.monomial_sum_index, tensorPower, decomposable, mul_comm,
      MvPolynomial.eval_monomial] using h
  refine hφT ?_
  rw [LinearMap.pi_apply_eq_sum_univ, ← Finset.sum_fiberwise_of_maps_to
    (g := m) (t := Finset.univ.image m) fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)]
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
  have hc := congrArg (fun p : MvPolynomial (Fin n) ℂ ↦ p.coeff (m j)) hp
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, ← Finset.sum_filter] at hc
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [hT.apply_eq (Finset.mem_filter.1 hi).2],
    ← Finset.smul_sum]
  exact (congrArg (T j • ·) hc).trans (smul_zero _)

/-- The symmetric rank is finite exactly for symmetric tensors. -/
@[category API, AMS 15]
theorem symmetricRank_ne_top_iff {T : Tensor d n} : symmetricRank T ≠ ⊤ ↔ IsSymmetric T := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.1 h
    obtain ⟨c, v, rfl⟩ := symmetricRank_le_iff.1 hr.ge
    intro σ i
    simp [Finset.sum_apply, (isSymmetric_tensorPower _) σ i]
  · intro hT
    obtain ⟨r, c, g, hg⟩ := Submodule.mem_span_set'.1 hT.mem_span
    choose v hv using fun j ↦ (g j).2
    refine ne_top_of_le_ne_top (ENat.natCast_ne_top r) (symmetricRank_le_iff.2 ⟨c, v, ?_⟩)
    simp [← hg, hv]

/-! ## An example: rank `3` and border rank `2` -/

/-- The tensor $W = e_0 \otimes e_0 \otimes e_1 + e_0 \otimes e_1 \otimes e_0 +
e_1 \otimes e_0 \otimes e_0$ on $\mathbb{C}^2$. -/
def wTensor : Tensor 3 2 :=
  decomposable ![![1, 0], ![1, 0], ![0, 1]] + decomposable ![![1, 0], ![0, 1], ![1, 0]] +
    decomposable ![![0, 1], ![1, 0], ![1, 0]]

/-- Two tensors of order `3` are equal if their entries agree. -/
@[category API, AMS 15]
theorem ext_three {S T : Tensor 3 n} (h : ∀ a b c, S ![a, b, c] = T ![a, b, c]) : S = T := by
  ext i
  rw [show i = ![i 0, i 1, i 2] by ext k; fin_cases k <;> rfl]
  exact h _ _ _

/-- $W = \tfrac12 (e_0 + e_1)^{\otimes 3} - \tfrac12 (e_0 - e_1)^{\otimes 3} - e_1^{\otimes 3}$ has
symmetric rank at most `3`. -/
@[category test, AMS 15]
theorem symmetricRank_wTensor_le : symmetricRank wTensor ≤ 3 := by
  refine (symmetricRank_le_iff (r := 3)).2
    ⟨![1 / 2, -1 / 2, -1], ![![1, 1], ![1, -1], ![0, 1]], ext_three ?_⟩
  norm_num [wTensor, tensorPower, decomposable, Fin.sum_univ_three, Fin.prod_univ_three,
    Fin.forall_fin_two]

/-- $W$ is symmetric. -/
@[category test, AMS 15]
theorem isSymmetric_wTensor : IsSymmetric wTensor :=
  symmetricRank_ne_top_iff.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top 3) symmetricRank_wTensor_le)

/-- $W$ is concise. -/
@[category test, AMS 15]
theorem isConcise_wTensor : IsConcise wTensor := by
  intro k
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have h0 := congrFun hg (Function.update 0 (k + 1) 1)
  have h1 := congrFun hg 0
  fin_cases k <;> fin_cases a <;>
    simp_all [wTensor, decomposable, Fin.prod_univ_three, Function.update]

/-- $W$ is not a sum of two decomposable tensors. -/
@[category test, AMS 15]
theorem not_rank_wTensor_le : ¬ rank wTensor ≤ 2 := by
  intro h
  obtain ⟨v, hv⟩ := (rank_le_iff (r := 2) three_pos).1 h
  have h' a b c := congrFun hv ![a, b, c]
  simp [wTensor, decomposable, Fin.sum_univ_two, Fin.prod_univ_three, Fin.forall_fin_two] at h'
  grind

/-- $W$ has rank `3`. -/
@[category test, AMS 15]
theorem rank_wTensor : rank wTensor = 3 :=
  le_antisymm ((rank_le_symmetricRank three_pos _).trans symmetricRank_wTensor_le)
    (Order.add_one_le_of_lt (not_le.1 not_rank_wTensor_le))

/-- $W$ has symmetric rank `3` [CGLM08, Proposition 5.6]. -/
@[category test, AMS 15]
theorem symmetricRank_wTensor : symmetricRank wTensor = 3 :=
  le_antisymm symmetricRank_wTensor_le (rank_wTensor ▸ rank_le_symmetricRank three_pos _)

open Filter Topology in
/-- $W = \lim_{\varepsilon \to 0} \varepsilon^{-1}
((e_0 + \varepsilon e_1)^{\otimes 3} - e_0^{\otimes 3})$ has symmetric border rank at most `2`
[CGLM08, Example 6.6]. -/
@[category test, AMS 14 15]
theorem symmetricBorderRank_wTensor_le : symmetricBorderRank wTensor ≤ 2 := by
  let A : Tensor 3 2 := decomposable ![![1, 0], ![0, 1], ![0, 1]] +
    decomposable ![![0, 1], ![1, 0], ![0, 1]] + decomposable ![![0, 1], ![0, 1], ![1, 0]]
  have hg : Continuous fun ε : ℂ ↦ wTensor + ε • A + ε ^ 2 • tensorPower 3 ![0, 1] := by fun_prop
  refine (symmetricBorderRank_le_iff (r := 2)).2 <| mem_closure_of_tendsto (b := 𝓝[≠] 0)
    ((hg.tendsto' 0 wTensor (by simp)).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
  refine (symmetricRank_le_iff (r := 2)).2
    ⟨![ε⁻¹, -ε⁻¹], ![![1, ε], ![1, 0]], ext_three fun a b c ↦ ?_⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [wTensor, A, tensorPower, decomposable, Fin.prod_univ_three] <;> field_simp

/-- $W$ has border rank `2`, which is less than its rank. -/
@[category test, AMS 14 15]
theorem borderRank_wTensor : borderRank wTensor = 2 :=
  le_antisymm ((borderRank_le_symmetricBorderRank three_pos _).trans symmetricBorderRank_wTensor_le)
    (isConcise_wTensor.le_borderRank three_pos)

/-- $W$ has symmetric border rank `2`, as `border_comon_conjecture` predicts. -/
@[category test, AMS 14 15]
theorem symmetricBorderRank_wTensor : symmetricBorderRank wTensor = 2 :=
  le_antisymm symmetricBorderRank_wTensor_le
    (borderRank_wTensor ▸ borderRank_le_symmetricBorderRank three_pos _)

end ComonConjecture
