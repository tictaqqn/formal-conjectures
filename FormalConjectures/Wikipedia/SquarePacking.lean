/-
Copyright 2025 The Formal Conjectures Authors.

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
# Packing

This file contains a number of open problems related to the minimal size of a square (or circle)
that can contain a given number of unit squares (or circles).
In each case, we provide a known upper bound, and ask for the least such size.

*References:*
- [Wikipedia on packing of squares](https://en.wikipedia.org/wiki/Square_packing)
- [Wikipedia on packing of circles in a circle](https://en.wikipedia.org/wiki/Circle_packing_in_a_circle)
- [Wikipedia on packing of circles in a square](https://en.wikipedia.org/wiki/Circle_packing_in_a_square)
- Friedman, Erich (2009), "Packing unit squares in squares: a survey and new results",
  Electronic Journal of Combinatorics, 1000, Dynamic Survey 7
- Pirl, U. (1969),
  ["Der Mindestabstand von $n$ in der Einheitskreisscheibe gelegenen Punkten"](https://doi.org/10.1002/mana.19690400110),
  Mathematische Nachrichten, 40: 111–124
- A website with visualizations of packings:
  [link](https://erich-friedman.github.io/packing/)
- [Erich Friedman, Squares in Circles](https://erich-friedman.github.io/packing/squincir/)
- [The-Anh Vu-Le, Lean 4 proof of Squares in Circles](https://github.com/vltanh/lean4-squares-in-circles)
- [Kenta Kitamura, Lean proof of the exact three-square minimum for Formal Conjectures](https://github.com/KitaKen1/three-squares-in-a-circle-lean/blob/87bd2b6915933cf608a3cae6263c2500fe81f7ec/lean/ThreeSquares/Compressed/Main.lean#L216-L219)
-/

@[expose] public section

open EuclideanGeometry

open scoped NNReal

universe u

namespace SquarePacking

/--
A square of a particular side length as a subset of the Euclidean plane.
Not including border, so that squares that touch at the border are disjoint,
but a square internal to another shape is a subset of that shape.
-/
def Square (side : ℝ) : Set ℝ² :=
  {p : ℝ² | 0 < p 0 ∧ p 0 < side ∧ 0 < p 1 ∧ p 1 < side}

/--
The unit square as a subset of the Euclidean plane.
-/
def UnitSquare : Set ℝ² := Square 1

/--
A circle of a particular radius as a subset of the Euclidean plane.
The radius is a nonnegative real, so that `Circle r` is always the disc of radius $r$.
Not including border, so that circles that touch at the border are disjoint,
but a circle internal to another shape is a subset of that shape.
-/
def Circle (r : ℝ≥0) : Set ℝ² :=
  {p : ℝ² | p 0 ^ 2 + p 1 ^ 2 < (r : ℝ) ^ 2}

/--
The unit circle as a subset of the Euclidean plane.
-/
def UnitCircle : Set ℝ² := Circle 1

/--
A structure representing a packing of `n` isometric embeddings
of a set `s` inside a (presumably larger) set `S`.
-/
structure Packing (n : ℕ) (s : Set ℝ²) (S : Set ℝ²) where
  /-- The isometric equivalences
  that represent the transformations of the base shape to their locations in the packing. -/
  embeddings : Fin n → (ℝ² ≃ᵢ ℝ²)
  /-- The images of the embeddings are pairwise disjoint -/
  disjoint : Pairwise fun i j => Disjoint (embeddings i '' s) (embeddings j '' s)
  /-- The images of the embeddings are all inside the larger set `S` -/
  inside : ∀ i : Fin n, embeddings i '' s ⊆ S

/--
The degenerate circle is empty.
-/
@[category test, AMS 51]
theorem circle_zero : Circle 0 = ∅ := by
  ext p
  simp only [Circle, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt,
    NNReal.coe_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]
  positivity

/--
Criterion for a packing of `n` unit squares into a square of side length `L = l`. Square `i` has
centre `(x i, y i)` and rotation angle with cosine `c i` and sine `s i`. Any two squares are
separated by a line parallel to a side of one of them.
-/
@[category API, AMS 51]
private theorem nonempty_packing_unitSquare {n : ℕ} (l : ℚ) (c s x y : Fin n → ℚ)
    {L : ℝ} (hL : l = L)
    (hcs : ∀ i, c i ^ 2 + s i ^ 2 = 1)
    (hin : ∀ i, |c i| + |s i| < 2 * x i ∧ |c i| + |s i| < 2 * (l - x i) ∧
      |c i| + |s i| < 2 * y i ∧ |c i| + |s i| < 2 * (l - y i))
    (hsep : ∀ i j, i ≠ j → ∃ k ∈ [(i, j), (j, i)],
      ∃ d ∈ [(c k.1, s k.1), (-s k.1, c k.1), (-c k.1, -s k.1), (s k.1, -c k.1)],
        1 + |c k.1 * c k.2 + s k.1 * s k.2| + |c k.1 * s k.2 - s k.1 * c k.2| ≤
          2 * (d.1 * (x k.2 - x k.1) + d.2 * (y k.2 - y k.1))) :
    Nonempty (Packing n UnitSquare (Square L)) := by
  subst hL
  have hcs' (i) : (c i : ℝ) ^ 2 + (s i : ℝ) ^ 2 = 1 := mod_cast hcs i
  let e (i) : ℝ² ≃ᵢ ℝ² := .mk' (fun p => !₂[c i * (p 0 - 1 / 2) - s i * (p 1 - 1 / 2) + x i,
      s i * (p 0 - 1 / 2) + c i * (p 1 - 1 / 2) + y i])
    (fun q => !₂[c i * (q 0 - x i) + s i * (q 1 - y i) + 1 / 2,
      c i * (q 1 - y i) - s i * (q 0 - x i) + 1 / 2])
    (fun q => PiLp.ext <| Fin.forall_fin_two.2 ⟨by simp; linear_combination (q 0 - x i) * hcs' i,
      by simp; linear_combination (q 1 - y i) * hcs' i⟩)
    (.of_dist_eq fun p q => by
      simp [EuclideanSpace.dist_eq, Real.dist_eq]; congr 1
      linear_combination ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) * hcs' i)
  have hb (r : ℝ) {p} (hp : p ∈ UnitSquare) : (-|r| ≤ r * (2 * p 0 - 1) ∧ r * (2 * p 0 - 1) ≤ |r|) ∧
      -|r| ≤ r * (2 * p 1 - 1) ∧ r * (2 * p 1 - 1) ≤ |r| := by
    obtain ⟨h₀, h₁, h₂, h₃⟩ := hp
    and_intros <;> nlinarith [neg_abs_le r, le_abs_self r]
  refine ⟨e, fun i j hij => ?_, fun i => ?_⟩
  · obtain ⟨k, hk, d, hd, h⟩ := hsep i j hij
    suffices Disjoint (e k.1 '' UnitSquare) (e k.2 '' UnitSquare) by
      obtain rfl | rfl : k = (i, j) ∨ k = (j, i) := by simpa using hk
      exacts [this, this.symm]
    refine Set.disjoint_left.2 fun _ ⟨p, hp, hp'⟩ ⟨q, hq, hq'⟩ => ?_
    obtain ⟨h₀, h₁⟩ := Fin.forall_fin_two.1 (PiLp.ext_iff.1 (hq'.trans hp'.symm))
    simp [e, IsometryEquiv.mk'] at h₀ h₁ hd
    obtain ⟨hp₀, hp₁, hp₂, hp₃⟩ := hp
    rcases hd with rfl | rfl | rfl | rfl <;> rify at h <;>
      linarith [congr(c k.1 * $h₀), congr(c k.1 * $h₁), congr(s k.1 * $h₀), congr(s k.1 * $h₁),
        congr(p 0 * $(hcs' k.1)), congr(p 1 * $(hcs' k.1)), hcs' k.1,
        hb (c k.1 * c k.2 + s k.1 * s k.2) hq, hb (c k.1 * s k.2 - s k.1 * c k.2) hq]
  · rintro _ ⟨p, hp, rfl⟩
    have h := hin i
    rify at h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [e, IsometryEquiv.mk'] <;> linarith [hb (c i) hp, hb (s i) hp]

/--
Eleven unit squares can be packed into a square of side length < 3.877084.

Reference: [Wikipedia](https://en.wikipedia.org/wiki/Square_packing#In_a_square)
-/
@[category textbook, AMS 51]
theorem eleven_square_packing_in_square_bound :
    Nonempty (Packing 11 UnitSquare (Square 3.877084)) := by
  let c : ℚ := 573780 / 751021
  let s : ℚ := 484571 / 751021
  exact nonempty_packing_unitSquare 3.877084
    ![1, 1, 1, 1, 1, 1, c, c, c, c, c] ![0, 0, 0, 0, 0, 0, s, s, s, s, s]
    ![0.50000007, 3.37708389, 3.37708389, 3.37708388, 0.50000003, 2.37708376, 2.18852511,
      1.44057481, 0.70460816, 1.45255842, 2.34079648]
    ![0.50000003, 2.37708372, 3.37708386, 1.3445248, 3.3770839, 3.37708393, 1.91747082,
      1.25324999, 1.94060918, 2.60482994, 0.70460816]
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def least_eleven_square_packing_in_square.answer : ℝ := sorry

/--
What is the smallest square that can contain 11 unit squares?

Reference: [Wikipedia](https://en.wikipedia.org/wiki/Square_packing#In_a_square)
-/
@[category research open, question value, AMS 51]
theorem least_eleven_square_packing_in_square :
    IsLeast {x : ℝ | Nonempty (Packing 11 UnitSquare (Square x))}
      least_eleven_square_packing_in_square.answer := by
  sorry

/--
Seventeen unit squares can be packed into a square of side length < 4.6756.

Reference: [Wikipedia](https://en.wikipedia.org/wiki/Square_packing#In_a_square)
-/
@[category textbook, AMS 51]
theorem seventeen_square_packing_in_square_bound :
    Nonempty (Packing 17 UnitSquare (Square 4.6756)) := by
  let c : ℚ := 33820 / 44021
  let s : ℚ := 28179 / 44021
  exact nonempty_packing_unitSquare 4.6756
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, c, c, c, c, c, c, 3 / 5]
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, s, s, s, s, s, s, 4 / 5]
    ![4.175599, 3.17559, 2.34727, 4.175598, 1.500002, 0.500001, 4.175595, 0.500003, 0.500001,
      4.175595, 3.027149, 0.7042, 2.295314, 1.436032, 2.288571, 1.556739, 3.24403]
    ![1.500003, 0.500002, 4.175598, 2.613365, 0.500001, 0.500001, 4.175595, 1.500003, 4.175595,
      0.500002, 2.110526, 2.704202, 1.426669, 3.388062, 2.796774, 2.112914, 3.371276]
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def least_seventeen_square_packing_in_square.answer : ℝ := sorry

/--
What is the smallest square that can contain 17 unit squares?

Reference: [Wikipedia](https://en.wikipedia.org/wiki/Square_packing#In_a_square)
-/
@[category research open, question value, AMS 51]
theorem least_seventeen_square_packing_in_square :
    IsLeast {x : ℝ | Nonempty (Packing 17 UnitSquare (Square x))}
      least_seventeen_square_packing_in_square.answer := by
  sorry

/--
Three unit squares can be packed into a circle of radius $(5 \sqrt{17}) / 16 \approx 1.288$.

Reference: [Wikipedia](https://en.wikipedia.org/wiki/Square_packing#In_a_circle)
-/
@[category textbook, AMS 51]
theorem three_square_packing_in_circle_bound :
    Nonempty (Packing 3 UnitSquare (Circle ((5 * NNReal.sqrt 17) / 16))) := by
  sorry

noncomputable def least_three_square_packing_in_circle.answer : ℝ≥0 := (5 * NNReal.sqrt 17) / 16

set_option linter.style.formal_proof_palomar false in
/--
What is the smallest circle that can contain 3 unit squares?

The least radius is $5\sqrt{17}/16$. The-Anh Vu-Le proved optimality in
September 2026. Kenta Kitamura gave a separate Lean proof of this exact
`IsLeast` statement using the `SquarePacking` definitions in this file.

References: [Wikipedia](https://en.wikipedia.org/wiki/Square_packing#In_a_circle),
[Friedman's table](https://erich-friedman.github.io/packing/squincir/),
[Vu-Le's Lean proof](https://github.com/vltanh/lean4-squares-in-circles), and
[Kitamura's FC-target Lean proof](https://github.com/KitaKen1/three-squares-in-a-circle-lean/blob/87bd2b6915933cf608a3cae6263c2500fe81f7ec/lean/ThreeSquares/Compressed/Main.lean#L216-L219).
-/
@[category research solved, question value, AMS 51,
  formal_proof using lean4 at
    "https://github.com/KitaKen1/three-squares-in-a-circle-lean/blob/87bd2b6915933cf608a3cae6263c2500fe81f7ec/lean/ThreeSquares/Compressed/Main.lean#L216-L219"]
theorem least_three_square_packing_in_circle :
    IsLeast {r : ℝ≥0 | Nonempty (Packing 3 UnitSquare (Circle r))}
      least_three_square_packing_in_circle.answer := by
  sorry

/--
Twenty-one unit circles can be packed into a square of side length < 9.359.

Reference: [Visualizations](https://erich-friedman.github.io/packing/cirinsqu/)
-/
@[category textbook, AMS 51]
theorem twenty_one_circle_packing_in_square_bound :
    Nonempty (Packing 21 UnitCircle (Square 9.359)) := by
  -- The centres of the circles, multiplied by `10 ^ 4`.
  let c : Fin 21 → ℤ × ℤ := ![
    (10000, 10000), (10000, 49860), (10000, 83590), (11701, 29930), (20756, 66725),
    (30003, 10000), (31512, 83590), (31624, 49933), (31703, 29930), (47343, 63065),
    (48113, 18492), (48986, 40000), (51514, 83590), (66223, 10000), (66265, 50077),
    (66265, 70080), (66311, 30002), (83590, 19925), (83590, 40080), (83590, 60082),
    (83590, 83590)]
  have hin : ∀ i, 10 ^ 4 ≤ (c i).1 ∧ (c i).1 ≤ 83590 ∧ 10 ^ 4 ≤ (c i).2 ∧ (c i).2 ≤ 83590 := by
    decide +kernel
  have hsep : ∀ i j, i ≠ j → 4 * 10 ^ 8 ≤ ((c i).1 - (c j).1) ^ 2 + ((c i).2 - (c j).2) ^ 2 := by
    decide +kernel
  refine ⟨fun i => .addRight !₂[(c i).1 / 10 ^ 4, (c i).2 / 10 ^ 4], fun i j hij => ?_, fun i => ?_⟩
  · refine Set.disjoint_left.2 fun _ ⟨p, hp, hp'⟩ ⟨q, hq, hq'⟩ => ?_
    obtain ⟨h₀, h₁⟩ := Fin.forall_fin_two.1 (PiLp.ext_iff.1 (hq'.trans hp'.symm))
    simp [UnitCircle, Circle] at hp hq h₀ h₁
    have h₂ : (4 * 10 ^ 8 : ℝ) ≤ ((c i).1 - (c j).1) ^ 2 + ((c i).2 - (c j).2) ^ 2 :=
      mod_cast hsep i j hij
    rw [show ((c i).1 - (c j).1 : ℝ) = 10 ^ 4 * (q 0 - p 0) by linarith,
      show ((c i).2 - (c j).2 : ℝ) = 10 ^ 4 * (q 1 - p 1) by linarith] at h₂
    linarith [sq_nonneg (p 0 + q 0), sq_nonneg (p 1 + q 1)]
  · rintro _ ⟨p, hp, rfl⟩
    have h : (10 ^ 4 : ℝ) ≤ (c i).1 ∧ ((c i).1 : ℝ) ≤ 83590 ∧ (10 ^ 4 : ℝ) ≤ (c i).2 ∧
      ((c i).2 : ℝ) ≤ 83590 := mod_cast hin i
    simp [UnitCircle, Circle, Square] at hp ⊢
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]

def least_twenty_one_circle_packing_in_square.answer : ℝ := sorry

/--
What is the smallest square that can contain 21 unit circles?
-/
@[category research open, question value, AMS 51]
theorem least_twenty_one_circle_packing_in_square :
    IsLeast {x : ℝ | Nonempty (Packing 21 UnitCircle (Square x))}
      least_twenty_one_circle_packing_in_square.answer := by
  sorry

/--
Fifteen unit circles can be packed into a circle of radius
$1 + \sqrt{6 + 2/\sqrt{5} + 4 \sqrt{1 + 2/\sqrt{5}}} \approx 4.521$.

Reference:
Graham RL, Lubachevsky BD, Nurmela KJ, Ostergard PRJ.
Dense packings of congruent circles in a circle. Discrete Math 1998;181:139–154.
-/
@[category textbook, AMS 51]
theorem fifteen_circle_packing_in_circle_bound :
    Nonempty (Packing 15 UnitCircle
      (Circle (1 + NNReal.sqrt (6 + 2 / NNReal.sqrt 5 +
        4 * NNReal.sqrt (1 + 2 / NNReal.sqrt 5))))) := by
  -- Five centres form a regular pentagon with side `2` and apothem `y / 5`. The other ten centres
  -- are the outer vertices of the squares on its sides. We compute in the ring `K = ℤ[√5, y]`.
  have h5 : 2 / √5 = 2 / 5 * √5 := by field_simp; simp
  obtain ⟨y, hy⟩ : ∃ y, y = 5 * √(1 + 2 / 5 * √5) := ⟨_, rfl⟩
  have hy2 : y ^ 2 = 25 + 10 * √5 := by rw [hy, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hx : 0 ≤ √5 - 2.236 ∧ 0 ≤ 2.237 - √5 := by norm_num [Real.le_sqrt, Real.sqrt_le_left]
  have hy0 : 0 ≤ y - 6.88 ∧ 0 ≤ 6.885 - y := by
    constructor <;> nlinarith [Real.sqrt_nonneg (1 + 2 / 5 * √5)]
  let : Algebra (QuadraticAlgebra ℤ 5 0) ℝ :=
    (QuadraticAlgebra.lift ⟨√5, by simp⟩).toRingHom.toAlgebra
  let K := QuadraticAlgebra (QuadraticAlgebra ℤ 5 0) ⟨25, 10⟩ 0
  let E : K →ₐ[QuadraticAlgebra ℤ 5 0] ℝ := QuadraticAlgebra.lift ⟨y, by
    rw [← sq, hy2]; simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra]⟩
  have hEz (z : K) : E z = z.re.re + z.re.im * √5 + (z.im.re + z.im.im * √5) * y := by
    change z.re • (1 : ℝ) + z.im • y = _
    simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
  have hE (z : K) (h : ∀ i j : Fin 2, 0 ≤ (1000 * z.re.re + z.re.im * (2236 + i.1)) * 1000 +
      (1000 * z.im.re + z.im.im * (2236 + i.1)) * (6880 + 5 * j.1)) : 0 ≤ E z := by
    have h' (i j) := (Int.cast_le (R := ℝ)).2 (h i j)
    push_cast at h'
    simp [Fin.forall_fin_two] at h'
    linarith [hEz z, mul_nonneg (mul_nonneg hx.2 hy0.2) h'.1.1, mul_nonneg (mul_nonneg hx.2 hy0.1)
      h'.1.2, mul_nonneg (mul_nonneg hx.1 hy0.2) h'.2.1, mul_nonneg (mul_nonneg hx.1 hy0.1) h'.2.2]
  let c : Fin 15 → K × K :=
    let y : K := ⟨0, 1⟩; let g : K := ⟨⟨5, 5⟩, 0⟩; let s : K := y * ⟨⟨5, -1⟩, 0⟩
    let t := y * ⟨⟨-5, 3⟩, 0⟩; let u := y * ⟨⟨-3, 1⟩, 0⟩; let w := y * ⟨⟨2, -2⟩, 0⟩
    ![(2 * y, 10), (2 * y, -10), (u, g), (u, -g), (w, 0), (2 * y + 20, 10), (2 * y + 20, -10),
      (u + g - 10, g + s), (u + g - 10, -g - s), (2 * y + g - 10, 10 + s),
      (2 * y + g - 10, -10 - s), (w - g, t), (w - g, -t), (u - g, g + t), (u - g, -g - t)]
  have hin (i) := hE (⟨⟨600, 40⟩, ⟨80, 0⟩⟩ - ((c i).1 ^ 2 + (c i).2 ^ 2))
    (by revert i; decide +kernel)
  have hsep (i j) (h : i ≠ j) := hE (((c i).1 - (c j).1) ^ 2 + ((c i).2 - (c j).2) ^ 2 - 400)
    (by revert i j; decide +kernel)
  simp only [map_sub, map_add, map_pow, map_ofNat, hEz ⟨⟨600, 40⟩, ⟨80, 0⟩⟩, Int.cast_ofNat,
    Int.cast_zero] at hin hsep
  have hC (r) : Circle r = Metric.ball 0 r := by
    ext p
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg p) r.coe_nonneg, EuclideanSpace.real_norm_sq_eq]
    simp [Circle]
  refine ⟨fun i => .addRight !₂[E (c i).1 / 10, E (c i).2 / 10], fun i j hij => ?_, fun i => ?_⟩ <;>
    simp only [UnitCircle, hC, IsometryEquiv.image_ball]
  · refine Metric.ball_disjoint_ball ?_
    simp [EuclideanSpace.dist_eq, Real.dist_eq]
    exact Real.le_sqrt_of_sq_le (by linarith [hsep i j hij])
  · refine Metric.ball_subset_ball' ?_
    simp [EuclideanSpace.norm_eq, h5]
    exact Real.sqrt_le_sqrt (by linarith [hin i])

def least_fifteen_circle_packing_in_circle.answer : ℝ≥0 := sorry

/--
What is the smallest circle that can contain 15 unit circles?

Reference:
Graham RL, Lubachevsky BD, Nurmela KJ, Ostergard PRJ.
Dense packings of congruent circles in a circle. Discrete Math 1998;181:139–154.
[Pirl (1969)](https://doi.org/10.1002/mana.19690400110) conjectured this configuration to be optimal.
-/
@[category research open, question value, AMS 51]
theorem least_fifteen_circle_packing_in_circle :
    IsLeast {r : ℝ≥0 | Nonempty (Packing 15 UnitCircle (Circle r))}
      least_fifteen_circle_packing_in_circle.answer := by
  sorry

end SquarePacking
