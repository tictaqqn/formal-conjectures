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
# Erdős Problem 506

*References:*
- [erdosproblems.com/506](https://www.erdosproblems.com/506)
- [El67] Elliott, P. D. T. A., *On the number of circles determined by $n$ points*, Acta Math.
  Acad. Sci. Hungar. (1967), 181–188.
- [BaBa94] Bálintová, A. and Bálint, V., *On the number of circles determined by $n$ points in the
  Euclidean plane*, Acta Math. Hungar. (1994), 283–289.
- [PuSm] Purdy and Smith. No reference found.
-/

@[expose] public section

namespace Erdos506

open EuclideanGeometry

/--
The number of circles determined by a set of points `P` in the plane: the number of distinct
circles (spheres) passing through at least three of the points of `P`. (Three distinct points lie
on a common circle precisely when they are not collinear, so this counts exactly the circumcircles
of the non-collinear triples of `P`.)
-/
noncomputable def numCircles (P : Set ℝ²) : ℕ :=
  Set.ncard { s : Sphere ℝ² | 3 ≤ {p ∈ P | p ∈ s}.ncard }

def erdos_506.answer (n : ℕ) : ℕ := sorry

/--
What is the minimum number of circles determined by any $n$ points in $\mathbb{R}^2$, not all on a
circle?

There is clearly some non-degeneracy condition intended here - probably either that not all the
points are on a line, or the stronger condition that no three points are on a line.

The answer is known for $n > 393$ (see `erdos_506.variants.large_n`) but the problem appears to
remain open for small $n$ (see `erdos_506.variants.small_n`).
-/
-- Formalisation notes:
-- * Following Elliott, the non-degeneracy condition used here is the weaker of the two: the points
--   are not all on a line and not all on a circle.
-- * The hypothesis `4 ≤ n` is not a restriction of the problem, but excludes the degenerate range
--   where no admissible configuration exists: fewer than three points are collinear, and any three
--   non-collinear points lie on a common circle, so the set below is empty for `n < 4`.
@[category research open, question value, AMS 51 52]
theorem erdos_506 (n : ℕ) (hn : 4 ≤ n) :
    IsLeast { k : ℕ | ∃ P : Finset ℝ²,
        P.card = n ∧ ¬ Collinear ℝ (P : Set ℝ²) ∧ ¬ Cospherical (P : Set ℝ²) ∧
        numCircles (P : Set ℝ²) = k }
      (erdos_506.answer n) := by
  sorry

def erdos_506.variants.large_n.answer (n : ℕ) : ℕ := (n - 1).choose 2 + 1 - (n - 1) / 2

/--
For $n > 393$ the answer is $\binom{n-1}{2} + 1 - \left\lfloor \frac{n-1}{2} \right\rfloor$
(Elliott [El67], with the correction of Purdy and Smith [PuSm], also reported in [BaBa94]): this is
both a lower bound for every such configuration and is attained, e.g. by a circle with $n - 1$
points together with a single point off the circle.
-/
@[category research solved, question value, AMS 51 52]
theorem erdos_506.variants.large_n (n : ℕ) (hn : 393 < n) :
    IsLeast { k : ℕ | ∃ P : Finset ℝ²,
        P.card = n ∧ ¬ Collinear ℝ (P : Set ℝ²) ∧ ¬ Cospherical (P : Set ℝ²) ∧
        numCircles (P : Set ℝ²) = k }
      (erdos_506.variants.large_n.answer n) := by
  sorry

def erdos_506.variants.small_n.answer (n : ℕ) : ℕ := sorry

/--
The problem appears to remain open for small $n$: Elliott's answer is established only for
$n > 393$, so the minimum number of circles determined by $n$ points, not all on a line and not all
on a circle, is unknown for $n \le 393$.
-/
@[category research open, question value, AMS 51 52]
theorem erdos_506.variants.small_n (n : ℕ) (hn : 4 ≤ n) (hn' : n ≤ 393) :
    IsLeast { k : ℕ | ∃ P : Finset ℝ²,
        P.card = n ∧ ¬ Collinear ℝ (P : Set ℝ²) ∧ ¬ Cospherical (P : Set ℝ²) ∧
        numCircles (P : Set ℝ²) = k }
      (erdos_506.variants.small_n.answer n) := by
  sorry

/--
Segre's observation: the lower bound $\binom{n-1}{2}$ (without the correction of [PuSm]) is
already false for $n = 8$, as witnessed by the projection of a cube onto a plane. Hence the minimum
number of circles determined by $8$ such points is strictly less than $\binom{7}{2} = 21$.
-/
@[category research solved, AMS 51 52]
theorem erdos_506.variants.segre_n_eq_eight :
    ∃ P : Finset ℝ²,
      P.card = 8 ∧ ¬ Collinear ℝ (P : Set ℝ²) ∧ ¬ Cospherical (P : Set ℝ²) ∧
      numCircles (P : Set ℝ²) < (8 - 1).choose 2 := by
  classical
  -- Seven points of the circle of radius `5`, including three antipodal pairs, and its center.
  let P : Finset (ℤ × ℤ) := {0, (5, 0), (-5, 0), (0, 5), (0, -5), (3, 4), (-3, -4), (4, 3)}
  let φ (t : ℤ × ℤ) : ℝ² := !₂[(t.1 : ℝ), t.2]
  have hφ : φ.Injective := fun s t h => by simpa [φ, Prod.ext_iff] using h
  have hP {t} (ht : t ∈ P) : φ t ∈ (P.image φ : Set ℝ²) := Finset.mem_image_of_mem φ ht
  have hdist (t c) : dist (φ t) c = √((t.1 - c 0) ^ 2 + (t.2 - c 1) ^ 2) := by
    simp [φ, EuclideanSpace.dist_eq, Real.dist_eq]
  have hline {c r v} (h : dist (φ v) c = r) (h' : dist (φ (-v)) c = r)
      (h0 : dist (φ 0) c = r) : v = 0 := by
    rw [← h0, hdist, hdist, Real.sqrt_inj (by positivity) (by positivity)] at h h'
    simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_zero, Prod.snd_zero] at h h'
    have h1 : v.1 ^ 2 + v.2 ^ 2 = 0 := by rify at h h' ⊢; linarith
    exact Prod.ext (by simp; nlinarith) (by simp; nlinarith)
  have hcirc (t) : dist (φ t) 0 = 5 ↔ t.1 ^ 2 + t.2 ^ 2 = 5 ^ 2 := by
    rw [hdist, Real.sqrt_eq_iff_eq_sq (by positivity) (by simp)]
    norm_num [← @Int.cast_inj ℝ]
  have key {s s' : Sphere ℝ²} (A : Finset (ℤ × ℤ)) (hA : 3 ≤ A.card)
      (h : ∀ t ∈ A, φ t ∈ s ∧ φ t ∈ s') : s = s' := by
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 hA
    by_contra hs
    simpa [hφ.eq_iff, hac.symm, hbc.symm] using eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
      (by simp) hs (hφ.ne hab) (h a ha).1 (h b hb).1 (h c hc).1 (h a ha).2 (h b hb).2 (h c hc).2
  refine ⟨P.image φ, by rw [Finset.card_image_of_injective _ hφ]; rfl, fun h => ?_,
    fun ⟨c, r, h⟩ => ?_, ?_⟩
  · obtain ⟨v, hv⟩ := (collinear_iff_of_mem (hP (t := 0) (by decide))).1 h
    obtain ⟨a, ha⟩ := hv _ (hP (t := (5, 0)) (by decide))
    obtain ⟨b, hb⟩ := hv _ (hP (t := (0, 5)) (by decide))
    have h1 := congr($ha 0 * $hb 1)
    have h2 := congr($ha 1 * $hb 0)
    simp [φ] at h1 h2
    grind
  · exact absurd (hline (h _ (hP (t := (5, 0)) (by decide))) (h _ (hP (by decide)))
      (h _ (hP (by decide)))) (by decide)
  simp only [numCircles, Finset.mem_coe, ← Finset.coe_filter, Set.ncard_coe_finset,
    Finset.filter_image, Finset.card_image_of_injective _ hφ]
  let T := P.filter fun t => t.1 ^ 2 + t.2 ^ 2 = 5 ^ 2
  let C := P.powerset.filter fun A => 3 ≤ A.card ∧ (3 ≤ (A ∩ T).card → A = T) ∧
    ∀ v ∈ A, -v ∈ A → 0 ∈ A → v = 0
  let g (s : Sphere ℝ²) := P.filter (φ · ∈ s)
  have hg {s t} (h : t ∈ g s) : φ t ∈ s := (Finset.mem_filter.1 h).2
  refine (Set.ncard_le_ncard_of_injOn (t := (C : Set (Finset (ℤ × ℤ)))) g (fun s hs => ?_)
    fun s hs s' hs' h => key (g s) hs fun t ht => ⟨hg ht, hg (h ▸ ht)⟩).trans_lt ?_
  · refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), hs, fun h3 => ?_,
      fun v hv hv' h0 => hline (hg hv) (hg hv') (hg h0)⟩
    rw [key (s' := ⟨0, 5⟩) _ h3 fun t ht => ⟨hg (Finset.mem_inter.1 ht).1,
      (hcirc t).2 (Finset.mem_filter.1 (Finset.mem_inter.1 ht).2).2⟩]
    exact Finset.filter_congr fun t _ => hcirc t
  · rw [Set.ncard_coe_finset, show C.card = 19 by decide +kernel]; decide

end Erdos506
