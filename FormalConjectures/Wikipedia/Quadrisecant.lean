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
# Quadrisecants of wild knots

A *quadrisecant* of a knot is given by four collinear points of the knot. Every non-trivial tame
knot or link in $\mathbb{R}^3$ has a quadrisecant [Ku94]. Kuperberg conjectured that every wild arc
has infinitely many quadrisecants [Ku94]. Wikipedia states the conjecture for wild knots.

*References:*
- [Wikipedia: Quadrisecant](https://en.wikipedia.org/wiki/Quadrisecant)
- [Wikipedia: Wild knot](https://en.wikipedia.org/wiki/Wild_knot)
- [Ku94] G. Kuperberg, [*Quadrisecants of knots and links*](https://arxiv.org/abs/math/9712205),
  J. Knot Theory Ramifications **3** (1994), 41–50.
- [FA48] R. H. Fox and E. Artin, *Some wild cells and spheres in three-dimensional space*,
  Ann. of Math. **49** (1948), 979–990.
-/

@[expose] public section

open Metric Module
open scoped EuclideanGeometry Topology

namespace Quadrisecant

/-- A *knot* is the image of an injective continuous map from the circle to $\mathbb{R}^3$. -/
def IsKnot (K : Set ℝ³) : Prop :=
  ∃ f : Circle → ℝ³, Continuous f ∧ Function.Injective f ∧ Set.range f = K

/-- A *link* is the image of an injective continuous map from a disjoint union of finitely many
circles to $\mathbb{R}^3$. -/
def IsLink (L : Set ℝ³) : Prop :=
  ∃ (k : ℕ) (f : Fin k × Circle → ℝ³), Continuous f ∧ Function.Injective f ∧ Set.range f = L

/-- An *arc* is the image of an injective continuous map from $[0, 1]$ to $\mathbb{R}^3$. -/
def IsArc (A : Set ℝ³) : Prop :=
  ∃ f : unitInterval → ℝ³, Continuous f ∧ Function.Injective f ∧ Set.range f = A

/-- A set is *polygonal* if it is a union of finitely many segments. -/
def IsPolygonal (P : Set ℝ³) : Prop :=
  ∃ S : Set (ℝ³ × ℝ³), S.Finite ∧ P = ⋃ e ∈ S, segment ℝ e.1 e.2

/-- A set is *tame* if some homeomorphism of $\mathbb{R}^3$ carries it onto a polygonal set. For
links this is [Ku94, Definition 5.1]. A knot or an arc that is not tame is called *wild*. Wild arcs
exist [FA48]. -/
def IsTame (K : Set ℝ³) : Prop :=
  ∃ h : ℝ³ ≃ₜ ℝ³, IsPolygonal (h '' K)

/-- A link is *trivial* if some homeomorphism of $\mathbb{R}^3$ carries it into a plane. This is the
definition in the introduction of [Ku94]. -/
def IsTrivial (L : Set ℝ³) : Prop :=
  ∃ (h : ℝ³ ≃ₜ ℝ³) (P : AffineSubspace ℝ ℝ³), finrank ℝ P.direction = 2 ∧ h '' L ⊆ P

/-- The *quadrisecants* of $K$ are the sets of four collinear points of $K$. In
[Ku94, Definition 1.5] a quadrisecant is a segment with both endpoints in $K$, together with two
points of $K$ in its interior. This is the same notion, see `mem_quadrisecants_iff`.

Wikipedia calls the line through the four points a quadrisecant, see `quadrisecantLines`. The two
notions agree on whether a quadrisecant exists. They differ in the count: a line that meets $K$ in
infinitely many points contains infinitely many quadrisecants. Counting lines would give a stronger
statement than the one in [Ku94]. -/
def quadrisecants (K : Set ℝ³) : Set (Finset ℝ³) :=
  {Q | (Q : Set ℝ³) ⊆ K ∧ Q.card = 4 ∧ Collinear ℝ (Q : Set ℝ³)}

/-- **Quadrisecants of wild knots.** Every wild knot in $\mathbb{R}^3$ has infinitely many
quadrisecants. Wikipedia states the conjecture for wild knots and refers to [Ku94].

The statement counts sets of four collinear points, as in [Ku94, Definition 1.5]. Wikipedia calls a
line through four points of the knot a quadrisecant. A version that counts lines would be
stronger. -/
@[category research open, AMS 57]
theorem wild_knot_quadrisecants {K : Set ℝ³} (hK : IsKnot K) (hwild : ¬ IsTame K) :
    (quadrisecants K).Infinite := by
  sorry

/-- **Kuperberg's conjecture** [Ku94, Conjecture 6.4]: every wild arc in $\mathbb{R}^3$ has
infinitely many quadrisecants. -/
@[category research open, AMS 57]
theorem wild_knot_quadrisecants.variants.wild_arc {A : Set ℝ³} (hA : IsArc A)
    (hwild : ¬ IsTame A) : (quadrisecants A).Infinite := by
  sorry

/-- Every non-trivial tame knot or link in $\mathbb{R}^3$ has a quadrisecant
[Ku94, Theorem 1.3]. -/
@[category research solved, AMS 57]
theorem wild_knot_quadrisecants.variants.tame_link {L : Set ℝ³} (hL : IsLink L)
    (htame : IsTame L) (hnontrivial : ¬ IsTrivial L) : (quadrisecants L).Nonempty := by
  sorry

/-- Every knot is a link. -/
@[category API, AMS 57]
theorem IsKnot.isLink {K : Set ℝ³} (hK : IsKnot K) : IsLink K := by
  obtain ⟨f, hf, hfi, rfl⟩ := hK
  refine ⟨1, fun x ↦ f x.2, by fun_prop, fun x y h ↦ ?_, ?_⟩
  · exact Prod.ext (Subsingleton.elim _ _) (hfi h)
  · exact (Prod.snd_surjective (α := Fin 1)).range_comp f

/-- A larger set has at least the quadrisecants of the smaller one. -/
@[category API, AMS 57]
theorem quadrisecants_mono {K L : Set ℝ³} (h : K ⊆ L) : quadrisecants K ⊆ quadrisecants L :=
  fun _ hQ ↦ ⟨hQ.1.trans h, hQ.2⟩

/-- A set of points of $K$ is a quadrisecant if and only if it consists of the endpoints $a, d$ of
a segment and two distinct points $b, c$ in its interior. This is [Ku94, Definition 1.5]. -/
@[category API, AMS 57]
theorem mem_quadrisecants_iff {K : Set ℝ³} {Q : Finset ℝ³} :
    Q ∈ quadrisecants K ↔ (Q : Set ℝ³) ⊆ K ∧
      ∃ a b c d : ℝ³, (Q : Set ℝ³) = {a, b, c, d} ∧ b ≠ c ∧ Sbtw ℝ a b d ∧ Sbtw ℝ a c d := by
  classical
  refine and_congr_right fun _ ↦
    ⟨fun ⟨hQ, hcol⟩ ↦ ?_, fun ⟨a, b, c, d, hQ, hbc, hb, hc⟩ ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (hQ ▸ by norm_num : 1 < Q.card)
    have hinj := AffineMap.lineMap_injective ℝ hpq
    obtain ⟨R, -, rfl⟩ : ∃ R : Finset ℝ, (R : Set ℝ) ⊆ Set.univ ∧
        R.image (AffineMap.lineMap p q) = Q := by
      refine Finset.subset_set_image_iff.1 fun x hx ↦ ?_
      simpa using mem_affineSpan_pair_iff_exists_lineMap_eq.1
        (hcol.mem_affineSpan_of_mem_of_ne hp hq hx hpq)
    have hR : R.card = 4 := (Finset.card_image_of_injective R hinj).symm.trans hQ
    let f := R.orderEmbOfFin hR
    have hf {i j k : Fin 4} (hij : i < j) (hjk : j < k) : Sbtw ℝ (AffineMap.lineMap p q (f i))
        (AffineMap.lineMap p q (f j)) (AffineMap.lineMap p q (f k)) :=
      hinj.sbtw_map_iff.2 ⟨.of_le_of_le (f.monotone hij.le) (f.monotone hjk.le),
        f.injective.ne hij.ne', f.injective.ne hjk.ne⟩
    refine ⟨_, _, _, _, ?_, hinj.ne (f.injective.ne (by decide : (1 : Fin 4) ≠ 2)),
      hf (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 3),
      hf (by decide : (0 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3)⟩
    rw [Finset.coe_image, ← R.range_orderEmbOfFin hR, ← Set.range_comp]
    ext x
    simp [Fin.exists_fin_succ, eq_comm, f]
  · rw [show Q = {a, b, c, d} from Finset.coe_injective (by simpa using hQ)]
    have := hb.left_ne_right
    grind [Sbtw]
  · rw [hQ]
    refine (collinear_insert_insert_of_mem_affineSpan_pair hb.wbtw.mem_affineSpan
      hc.wbtw.mem_affineSpan).subset ?_
    grind

/-- The lines that meet $K$ in at least four points. Wikipedia calls these lines the quadrisecants
of $K$. -/
def quadrisecantLines (K : Set ℝ³) : Set (AffineSubspace ℝ ℝ³) :=
  {ℓ | finrank ℝ ℓ.direction = 1 ∧ 4 ≤ (K ∩ ℓ).encard}

/-- The lines that meet $K$ in at least four points are exactly the lines through the quadrisecants
of $K$. -/
@[category API, AMS 57]
theorem image_affineSpan_quadrisecants (K : Set ℝ³) :
    (fun Q : Finset ℝ³ ↦ affineSpan ℝ (Q : Set ℝ³)) '' quadrisecants K = quadrisecantLines K := by
  ext ℓ
  constructor
  · rintro ⟨Q, ⟨hQK, hQ, hcol⟩, rfl⟩
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (hQ ▸ by norm_num : 1 < Q.card)
    beta_reduce
    refine ⟨?_, ?_⟩
    · rw [← hcol.affineSpan_eq_of_ne hp hq hpq, direction_affineSpan, vectorSpan_pair_rev,
        finrank_span_singleton]
      exact vsub_ne_zero.2 hpq.symm
    · rw [← Nat.cast_ofNat, ← hQ, ← Set.encard_coe_eq_coe_finsetCard]
      exact Set.encard_le_encard (Set.subset_inter hQK (subset_affineSpan ℝ _))
  · rintro ⟨hℓ, h4⟩
    have hcol : Collinear ℝ (ℓ : Set ℝ³) := collinear_iff_finrank_le_one.2 hℓ.le
    obtain ⟨Q, hQ, hQ4⟩ := Set.exists_subset_encard_eq h4
    lift Q to Finset ℝ³ using Set.finite_of_encard_eq_coe (k := 4) hQ4
    rw [Set.encard_coe_eq_coe_finsetCard] at hQ4
    have hcard : Q.card = 4 := by exact_mod_cast hQ4
    have hQcol := hcol.subset (hQ.trans Set.inter_subset_right)
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (hcard ▸ by norm_num : 1 < Q.card)
    refine ⟨Q, ⟨hQ.trans Set.inter_subset_left, hcard, hQcol⟩, ?_⟩
    beta_reduce
    rw [← hQcol.affineSpan_eq_of_ne hp hq hpq, hcol.affineSpan_eq_of_ne (hQ hp).2 (hQ hq).2 hpq,
      AffineSubspace.affineSpan_coe]

/-- If infinitely many lines meet $K$ in at least four points, then $K$ has infinitely many
quadrisecants. The converse fails for a segment, see `infinite_quadrisecants_segment` and
`quadrisecantLines_segment`. -/
@[category API, AMS 57]
theorem infinite_quadrisecants_of_infinite_lines {K : Set ℝ³}
    (h : (quadrisecantLines K).Infinite) : (quadrisecants K).Infinite :=
  .of_image _ (image_affineSpan_quadrisecants K ▸ h)

/-- A line that meets $K$ in infinitely many points contains infinitely many quadrisecants
of $K$. -/
@[category API, AMS 57]
theorem infinite_quadrisecants_of_line {K : Set ℝ³} {ℓ : AffineSubspace ℝ ℝ³}
    (hℓ : finrank ℝ ℓ.direction = 1) (h : (K ∩ ℓ).Infinite) : (quadrisecants K).Infinite := by
  classical
  refine fun hfin ↦ h ((hfin.biUnion fun Q _ ↦ Q.finite_toSet).subset fun x hx ↦ ?_)
  obtain ⟨T, hT, hT3⟩ := (h.sdiff (Set.finite_singleton x)).exists_subset_card_eq 3
  have hxT : x ∉ T := fun hx ↦ (hT hx).2 rfl
  have hQ : ((insert x T : Finset ℝ³) : Set ℝ³) ⊆ K ∩ ℓ := by
    rw [Finset.coe_insert]
    exact Set.insert_subset hx fun y hy ↦ (hT hy).1
  refine Set.mem_biUnion (x := insert x T) ⟨hQ.trans Set.inter_subset_left, ?_, ?_⟩ (by simp)
  · rw [Finset.card_insert_of_notMem hxT, hT3]
  · exact (collinear_iff_finrank_le_one.2 hℓ.le).subset (hQ.trans Set.inter_subset_right)

/-- A segment between two distinct points is an arc. -/
@[category test, AMS 57]
theorem isArc_segment {a b : ℝ³} (hab : a ≠ b) : IsArc (segment ℝ a b) := by
  refine ⟨fun t ↦ AffineMap.lineMap a b (t : ℝ), by fun_prop, ?_, ?_⟩
  · exact (AffineMap.lineMap_injective ℝ hab).comp Subtype.val_injective
  · rw [segment_eq_image_lineMap, ← Subtype.range_coe (s := Set.Icc (0 : ℝ) 1), ← Set.range_comp]
    rfl

/-- A segment is tame. -/
@[category test, AMS 57]
theorem isTame_segment (a b : ℝ³) : IsTame (segment ℝ a b) :=
  ⟨.refl _, {(a, b)}, by simp⟩

/-- A segment between two distinct points has infinitely many quadrisecants. So a tame arc can have
infinitely many quadrisecants as well. -/
@[category test, AMS 57]
theorem infinite_quadrisecants_segment {a b : ℝ³} (hab : a ≠ b) :
    (quadrisecants (segment ℝ a b)).Infinite := by
  refine infinite_quadrisecants_of_line (ℓ := line[ℝ, a, b]) ?_ ?_
  · rw [direction_affineSpan, vectorSpan_pair_rev, finrank_span_singleton]
    exact vsub_ne_zero.2 hab.symm
  · rw [← affineSegment_eq_segment, Set.inter_eq_left.2 (affineSegment_subset_affineSpan ℝ a b)]
    exact (Set.Icc_infinite one_pos).image (AffineMap.lineMap_injective ℝ hab).injOn

/-- Only one line meets a segment in at least four points, namely the line through its
endpoints. -/
@[category test, AMS 57]
theorem quadrisecantLines_segment {a b : ℝ³} (hab : a ≠ b) :
    quadrisecantLines (segment ℝ a b) = {line[ℝ, a, b]} := by
  have hsub : segment ℝ a b ⊆ line[ℝ, a, b] :=
    affineSegment_eq_segment ℝ a b ▸ affineSegment_subset_affineSpan ℝ a b
  rw [← image_affineSpan_quadrisecants, Set.eq_singleton_iff_nonempty_unique_mem]
  refine ⟨(infinite_quadrisecants_segment hab).nonempty.image _, ?_⟩
  rintro _ ⟨Q, ⟨hQK, hQ, hcol⟩, rfl⟩
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (hQ ▸ by norm_num : 1 < Q.card)
  beta_reduce
  rw [← hcol.affineSpan_eq_of_ne hp hq hpq]
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne (hsub (hQK hp)) (hsub (hQK hq)) hpq

/-- A set of points on a round sphere has no quadrisecants, because a line meets the sphere in at
most two points. -/
@[category test, AMS 57]
theorem quadrisecants_eq_empty_of_cospherical {K : Set ℝ³}
    (hK : EuclideanGeometry.Cospherical K) : quadrisecants K = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun Q ⟨hQK, hQ, hcol⟩ ↦ ?_
  obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ :=
    Finset.two_lt_card.1 (hQ ▸ by norm_num : 2 < Q.card)
  refine affineIndependent_iff_not_collinear_set.1
    (hK.affineIndependent_of_mem_of_ne (hQK hp) (hQK hq) (hQK hr) hpq hpr hqr) (hcol.subset ?_)
  simp [Set.insert_subset_iff, hp, hq, hr]

/-- The unit circle in the plane $x_2 = 0$. -/
def unitCircle : Set ℝ³ := {x | ‖x‖ = 1 ∧ x 2 = 0}

/-- The unit circle is a knot. -/
@[category test, AMS 57]
theorem isKnot_unitCircle : IsKnot unitCircle := by
  have hnorm (x : ℝ³) : ‖x‖ = 1 ↔ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  refine ⟨fun z ↦ !₂[(z : ℂ).re, (z : ℂ).im, 0], by fun_prop, fun z w h ↦ ?_, ?_⟩
  · exact Circle.ext (Complex.ext (by simpa using congr($h 0)) (by simpa using congr($h 1)))
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      have := Circle.normSq_coe z
      simp_all [unitCircle, Complex.normSq_apply, ← sq]
    · rintro ⟨h1, h2⟩
      have hz : ‖(⟨x 0, x 1⟩ : ℂ)‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
        linear_combination (hnorm x).1 h1 - x 2 * h2
      refine ⟨⟨⟨x 0, x 1⟩, mem_sphere_zero_iff_norm.2 hz⟩, ?_⟩
      ext i
      fin_cases i <;> simp [h2]

/-- The unit circle is trivial. -/
@[category test, AMS 57]
theorem isTrivial_unitCircle : IsTrivial unitCircle := by
  have : Fact (finrank ℝ ℝ³ = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine ⟨.refl _, (ℝ ∙ (EuclideanSpace.single 2 1 : ℝ³))ᗮ.toAffineSubspace, ?_, ?_⟩
  · rw [Submodule.toAffineSubspace_direction]
    exact Submodule.finrank_orthogonal_span_singleton (by simp)
  · rintro _ ⟨x, hx, rfl⟩
    simpa [Submodule.mem_orthogonal_singleton_iff_inner_right,
      EuclideanSpace.inner_single_left] using hx.2

/-- The square $|x_0| + |x_1| = 1$ in the plane $x_2 = 0$ is polygonal. -/
@[category test, AMS 57]
theorem isPolygonal_square : IsPolygonal {x | |x 0| + |x 1| = 1 ∧ x 2 = 0} := by
  let e (i : Fin 3) : ℝ³ := EuclideanSpace.single i 1
  refine ⟨{e 0, -e 0} ×ˢ {e 1, -e 1}, Set.toFinite _, ?_⟩
  ext y
  simp only [Set.mem_iUnion, Set.mem_prod, Prod.exists, exists_prop]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨if 0 ≤ y 0 then e 0 else -e 0, if 0 ≤ y 1 then e 1 else -e 1, by grind, |y 0|, |y 1|,
      abs_nonneg _, abs_nonneg _, h1, ?_⟩
    ext i
    fin_cases i <;> split_ifs <;> simp_all [e, abs_of_neg, abs_of_nonneg]
  · rintro ⟨u, v, ⟨hu, hv⟩, a, b, ha, hb, hab, rfl⟩
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      simpa [e, abs_of_nonneg, ha, hb] using hab

/-- The unit circle is tame. A homeomorphism of $\mathbb{R}^3$ that rescales each ray from the
origin carries it onto a square. -/
@[category test, AMS 57]
theorem isTame_unitCircle : IsTame unitCircle := by
  let N : Seminorm ℝ ℝ³ :=
    ∑ i, (normSeminorm ℝ ℝ).comp (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).toLinearMap
  have hN (x : ℝ³) : N x = |x 0| + |x 1| + |x 2| := by simp [N, Fin.sum_univ_three]
  have hle (x : ℝ³) : ‖x‖ ≤ N x := by
    rw [hN, EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity), Fin.sum_univ_three]
    simp only [Real.norm_eq_abs]
    nlinarith [mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1)),
      mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 2)),
      mul_nonneg (abs_nonneg (x 1)) (abs_nonneg (x 2))]
  have ht₀ : N.ball 0 1 ∈ 𝓝 0 := N.ball_mem_nhds (by simp_rw [funext hN]; fun_prop) one_pos
  have htb : Bornology.IsVonNBounded ℝ (N.ball 0 1) :=
    (NormedSpace.isVonNBounded_ball ℝ ℝ³ 1).subset fun x hx ↦ by
      simp only [Seminorm.mem_ball, mem_ball, dist_zero_right, sub_zero] at hx ⊢
      exact (hle x).trans_lt hx
  let h := gaugeRescaleHomeomorph (ball (0 : ℝ³) 1) (N.ball 0 1) (convex_ball 0 1)
    (ball_mem_nhds 0 one_pos) (NormedSpace.isVonNBounded_ball ℝ ℝ³ 1) (N.convex_ball 0 1) ht₀ htb
  have hsymm (y : ℝ³) : h.symm y = (N y / ‖y‖) • y := by
    change gaugeRescale _ _ y = _
    rw [gaugeRescale_def, N.gauge_ball, gauge_unit_ball]
  suffices h '' unitCircle = {x | |x 0| + |x 1| = 1 ∧ x 2 = 0} from
    ⟨h, this ▸ isPolygonal_square⟩
  ext y
  rw [h.image_eq_preimage_symm, Set.mem_preimage, hsymm]
  rcases eq_or_ne y 0 with rfl | hy
  · simp [unitCircle]
  · have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
    have hNy : 0 < N y := (norm_pos_iff.2 hy).trans_le (hle y)
    have : ‖(N y / ‖y‖) • y‖ = N y := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hy']
    simp only [unitCircle, Set.mem_ofPred_eq, this, PiLp.smul_apply, smul_eq_mul, mul_eq_zero,
      div_eq_zero_iff, hy', hNy.ne', false_or]
    refine and_congr_left fun h2 ↦ ?_
    rw [hN, h2, abs_zero, add_zero]

/-- The unit circle has no quadrisecants. It is a tame and trivial knot. So the conjecture needs the
word "wild", and the theorem on tame links needs the word "non-trivial". -/
@[category test, AMS 57]
theorem quadrisecants_unitCircle : quadrisecants unitCircle = ∅ :=
  quadrisecants_eq_empty_of_cospherical ⟨0, 1, fun x hx ↦ by simpa using hx.1⟩

end Quadrisecant
