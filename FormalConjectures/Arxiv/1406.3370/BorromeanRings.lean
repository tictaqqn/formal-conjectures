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
# Forming the Borromean rings out of planar curves

The Borromean rings cannot be formed from three round circles, but they can be formed from three
ellipses. Howards conjectured that three planar curves can always be moved rigidly to form the
Borromean rings, unless all three are circles. He proved this for polygons.

Cook conjectured the same for all unknotted closed curves [Ho13, Conjecture 1.1]. Howards
conjectured that this is false [Ho13, Conjecture 3.1].

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Borromean_rings)
- [Ho13] H. N. Howards, *Forming the Borromean rings out of arbitrary polygonal unknots*, J. Knot
  Theory Ramifications 22 (2013), 1350083, https://doi.org/10.1142/S0218216513500831
  ([arXiv:1406.3370](https://arxiv.org/abs/1406.3370)). The numbering is that of the arXiv version.
- [FS87] M. H. Freedman and R. K. Skora, *Strange actions of groups on spheres*, J. Differential
  Geom. 25 (1987), 75–98.
-/

@[expose] public section

open Module
open scoped EuclideanGeometry

namespace Arxiv.«1406.3370»

/-- A *simple closed curve* is the image of an injective continuous map from the circle to
$\mathbb{R}^3$. -/
def IsSimpleClosedCurve (K : Set ℝ³) : Prop :=
  ∃ f : Circle → ℝ³, Continuous f ∧ Function.Injective f ∧ Set.range f = K

/-- A *round circle* consists of the points of a plane that have a fixed positive distance from a
point of the plane. -/
def IsRoundCircle (K : Set ℝ³) : Prop :=
  ∃ (P : AffineSubspace ℝ ℝ³) (c : ℝ³) (r : ℝ), finrank ℝ P.direction = 2 ∧ c ∈ P ∧ 0 < r ∧
    K = (P : Set ℝ³) ∩ Metric.sphere c r

/-- The ellipse with center $0$ in the plane $x_i = 0$ that has semiaxis $2$ in the direction of
$x_{i+1}$ and semiaxis $1$ in the direction of $x_{i+2}$. The indices are modulo $3$. -/
def ellipse (i : Fin 3) : Set ℝ³ := {x | x i = 0 ∧ (x (i + 1) / 2) ^ 2 + x (i + 2) ^ 2 = 1}

/-- The standard *Borromean rings*: three ellipses in the three coordinate planes. -/
def borromeanRings : Set ℝ³ := ⋃ i, ellipse i

/-- `CanFormBorromeanRings K` says that the sets `K 0`, `K 1` and `K 2` can be moved by isometries
so that some homeomorphism of $\mathbb{R}^3$ carries their union onto the standard Borromean rings.
Isometries include reflections. For a planar set this makes no difference, because the reflection
in its plane fixes it. The homeomorphism may reverse the orientation. This makes no difference
either, because $x \mapsto -x$ maps each ellipse to itself. -/
def CanFormBorromeanRings (K : Fin 3 → Set ℝ³) : Prop :=
  ∃ (g : Fin 3 → ℝ³ ≃ᵃⁱ[ℝ] ℝ³) (h : ℝ³ ≃ₜ ℝ³), h '' ⋃ i, g i '' K i = borromeanRings

/-- **Howards' conjecture** [Ho13, Conjecture 3.2]. Any three planar simple closed curves can be
used to form the Borromean rings as long as at least one is not a circle. The curves keep their
size: only rigid motions are allowed, not scaling. -/
@[category research open, AMS 57]
theorem planar_curves_form_borromean_rings (K : Fin 3 → Set ℝ³)
    (hK : ∀ i, IsSimpleClosedCurve (K i)) (hplanar : ∀ i, Coplanar ℝ (K i))
    (hcircle : ∃ i, ¬ IsRoundCircle (K i)) : CanFormBorromeanRings K := by
  sorry

/-- The Borromean rings cannot be formed from three round circles [FS87]. So the conjecture needs
the assumption that one curve is not a circle. -/
@[category research solved, AMS 57]
theorem planar_curves_form_borromean_rings.variants.circles (K : Fin 3 → Set ℝ³)
    (hK : ∀ i, IsRoundCircle (K i)) : ¬ CanFormBorromeanRings K := by
  sorry

/-- The conjecture holds for polygons. This is a special case of [Ho13, Theorem 2.6]. -/
@[category research solved, AMS 57]
theorem planar_curves_form_borromean_rings.variants.polygons (K : Fin 3 → Set ℝ³)
    (hK : ∀ i, IsSimpleClosedCurve (K i)) (hplanar : ∀ i, Coplanar ℝ (K i))
    (hpolygon : ∀ i, ∃ S : Set (ℝ³ × ℝ³), S.Finite ∧ K i = ⋃ e ∈ S, segment ℝ e.1 e.2) :
    CanFormBorromeanRings K := by
  sorry

/-! ### The ellipses satisfy the assumptions of the conjecture -/

/-- Each ellipse is a simple closed curve. -/
@[category test, AMS 57]
theorem isSimpleClosedCurve_ellipse (i : Fin 3) : IsSimpleClosedCurve (ellipse i) := by
  refine ⟨fun z ↦ .toLp 2 (Pi.single (i + 1) (2 * (z : ℂ).re) + Pi.single (i + 2) (z : ℂ).im),
    ?_, fun z w h ↦ ?_, Set.ext fun x ↦ ⟨?_, fun hx ↦ ?_⟩⟩
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  · have h1 := congr($h (i + 1))
    have h2 := congr($h (i + 2))
    refine Circle.ext (Complex.ext ?_ ?_)
    · fin_cases i <;> simpa using h1
    · fin_cases i <;> simpa using h2
  · rintro ⟨z, rfl⟩
    have := Circle.normSq_coe z
    rw [Complex.normSq_apply] at this
    fin_cases i <;> simp [ellipse] <;> linarith
  · refine ⟨⟨⟨x (i + 1) / 2, x (i + 2)⟩, ?_⟩, ?_⟩
    · refine mem_sphere_zero_iff_norm.2 ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_)
      rw [Complex.sq_norm, Complex.normSq_mk]
      linear_combination hx.2
    · have := hx.1
      ext j
      fin_cases i <;> fin_cases j <;> simp_all <;> ring

/-- Each ellipse is planar. -/
@[category test, AMS 57]
theorem coplanar_ellipse (i : Fin 3) : Coplanar ℝ (ellipse i) := by
  have : Fact (finrank ℝ ℝ³ = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let W : Submodule ℝ ℝ³ := (ℝ ∙ (EuclideanSpace.single i 1 : ℝ³))ᗮ
  have hW : finrank ℝ W = 2 := Submodule.finrank_orthogonal_span_singleton (by simp)
  refine coplanar_iff_finrank_le_two.2 ((Submodule.finrank_mono ?_).trans hW.le)
  rw [vectorSpan_def, Submodule.span_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  simp only [ellipse, Set.mem_ofPred_eq] at hx hy
  simp [W, Submodule.mem_orthogonal_singleton_iff_inner_right, EuclideanSpace.inner_single_left,
    hx.1, hy.1]

/-- The ellipses are not round circles. -/
@[category test, AMS 57]
theorem not_isRoundCircle_ellipse (i : Fin 3) : ¬ IsRoundCircle (ellipse i) := by
  rintro ⟨P, c, r, -, -, -, h⟩
  have key (x : ℝ³) (hx : x ∈ ellipse i) : ‖x - c‖ ^ 2 = r ^ 2 := by
    rw [h] at hx
    rw [← dist_eq_norm, hx.2]
  have h1 := key (.single (i + 1) 2) (by fin_cases i <;> simp [ellipse])
  have h2 := key (.single (i + 1) (-2)) (by fin_cases i <;> simp [ellipse])
  have h3 := key (.single (i + 2) 1) (by fin_cases i <;> simp [ellipse])
  have h4 := key (.single (i + 2) (-1)) (by fin_cases i <;> simp [ellipse])
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h1 h2 h3 h4
  fin_cases i <;> simp at h1 h2 h3 h4 <;> linarith

/-- The three ellipses of the standard Borromean rings can be used to form the Borromean rings. -/
@[category test, AMS 57]
theorem canFormBorromeanRings_ellipse : CanFormBorromeanRings ellipse :=
  ⟨fun _ ↦ .refl ℝ ℝ³, .refl ℝ³, by simp [borromeanRings]⟩

/-- The three ellipses are pairwise disjoint. -/
@[category test, AMS 57]
theorem disjoint_ellipse {i j : Fin 3} (hij : i ≠ j) : Disjoint (ellipse i) (ellipse j) := by
  refine Set.disjoint_left.2 fun x hi hj ↦ ?_
  simp only [ellipse, Set.mem_ofPred_eq] at hi hj
  fin_cases i <;> fin_cases j <;> simp at hij hi hj <;> grind

end Arxiv.«1406.3370»
