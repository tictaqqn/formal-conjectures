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
# Equiangular tight frames of $2d$ vectors in $\mathbb{C}^d$

Let $f_1, \dots, f_n$ be unit vectors in $\mathbb{C}^d$ with $n > d$, and let $F$ be the
$d \times n$ matrix with these columns. The *coherence* of the lines spanned by the columns is
$\max_{i \ne j} |f_i^* f_j|$. It is at least the Welch bound $\sqrt{(n - d) / (d (n - 1))}$. If
equality holds, then $F$ is called an *equiangular tight frame* of size $d \times n$.

Fallon and Iverson conjecture that an equiangular tight frame of size $d \times 2d$ exists for
every $d$. Iverson, Jasper and Mixon conjecture that it can be chosen to consist of two circulant
blocks. They prove this for all $d \le 165$.

*References:*
- [FI25] K. Fallon and J. W. Iverson, *On the optimal arrangement of $2d$ lines in
  $\mathbb{C}^d$*, Information and Inference 14(2) (2025), iaaf008,
  [doi:10.1093/imaiai/iaaf008](https://doi.org/10.1093/imaiai/iaaf008),
  [arXiv:2312.09975](https://arxiv.org/abs/2312.09975).
- [IJM24] J. W. Iverson, J. Jasper and D. G. Mixon, *More on the optimal arrangement of $2d$ lines
  in $\mathbb{C}^d$* (2024), [arXiv:2410.17379](https://arxiv.org/abs/2410.17379).
- [Gla26] A. Glazyrin, *New constructions of optimal arrangements of $2d$ lines in
  $\mathbb{C}^d$* (2026), [arXiv:2608.16116](https://arxiv.org/abs/2608.16116).

The numbers of theorems and conjectures refer to the arXiv versions.
-/

@[expose] public section

namespace Arxiv.«2312.09975»

open Matrix Manifold
open scoped ContDiff

/-- The Welch bound $\sqrt{(n - d) / (d (n - 1))}$ for the coherence of $n > d$ lines in
$\mathbb{C}^d$. -/
noncomputable def welchBound (d n : ℕ) : ℝ :=
  √((n - d) / (d * (n - 1)))

/--
`F` is an equiangular tight frame of size $d \times n$. Its columns $f_i$ are indexed by a type `ι`
with $n$ elements. The conditions are those of [FI25], Proposition 1. There one has $n > d$. This
holds in the conjectures below, where $n = 2d$ and $d > 0$.
-/
structure IsEquiangularTightFrame {d : ℕ} {ι : Type*} [Fintype ι] (F : Matrix (Fin d) ι ℂ) :
    Prop where
  /-- The columns are unit vectors. -/
  unit (i : ι) : (Fᴴ * F) i i = 1
  /-- For $i \ne j$ the modulus $|f_i^* f_j|$ is equal to the Welch bound. -/
  equiangular (i j : ι) (hij : i ≠ j) : ‖(Fᴴ * F) i j‖ = welchBound d (Fintype.card ι)
  /-- The frame is tight, that is, $F F^* = (n / d) I$. -/
  tight : F * Fᴴ = ((Fintype.card ι : ℂ) / d) • 1

/-- For $n = 2d$ the Welch bound is $1 / \sqrt{2d - 1}$. -/
@[category test, AMS 5 15 42]
theorem welchBound_two_mul {d : ℕ} (hd : 0 < d) : welchBound d (2 * d) = 1 / √(2 * d - 1) := by
  rw [welchBound, one_div, ← Real.sqrt_inv]
  congr 1
  push_cast
  field_simp
  ring

/--
A matrix with unit columns is an equiangular tight frame if and only if all $|f_i^* f_j|$ with
$i \ne j$ are equal and $F F^*$ is a multiple of the identity. This is the definition in [IJM24].
The common modulus and the multiple are then determined by $d$ and $n$.
-/
@[category API, AMS 5 15 42]
theorem isEquiangularTightFrame_iff {d : ℕ} {ι : Type*} [Fintype ι] {F : Matrix (Fin d) ι ℂ} :
    IsEquiangularTightFrame F ↔ (∀ i, (Fᴴ * F) i i = 1) ∧
      (∃ c : ℝ, ∀ i j, i ≠ j → ‖(Fᴴ * F) i j‖ = c) ∧ ∃ a : ℂ, F * Fᴴ = a • 1 := by
  classical
  refine ⟨fun h => ⟨h.unit, ⟨_, h.equiangular⟩, _, h.tight⟩, fun ⟨h1, ⟨c, hc⟩, a, ha⟩ => ?_⟩
  have hn : (d : ℂ) * a = Fintype.card ι := by
    simpa [ha, trace, h1] using trace_mul_comm F Fᴴ
  refine ⟨h1, fun i j hij => ?_, ?_⟩
  · have hG (k : ι) : (Fᴴ * F) i k * (Fᴴ * F) k i =
        (c : ℂ) ^ 2 + if i = k then 1 - (c : ℂ) ^ 2 else 0 := by
      rw [← (isHermitian_conjTranspose_mul_self F).apply k i, ← starRingEnd_apply,
        Complex.mul_conj']
      split_ifs with hik
      · simp [hik, h1]
      · simp [hc i k hik]
    have h : (Fᴴ * F * (Fᴴ * F)) i i = a := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc F, ha]
      simp [h1]
    simp [Matrix.mul_apply (M := Fᴴ * F), hG, Finset.sum_add_distrib] at h
    have h2 : (d : ℝ) * (1 + (Fintype.card ι - 1) * c ^ 2) = Fintype.card ι := by
      apply Complex.ofReal_injective
      push_cast
      linear_combination hn + d * h
    have hn1 : (1 : ℝ) < Fintype.card ι := by
      exact_mod_cast Fintype.one_lt_card_iff.2 ⟨i, j, hij⟩
    have hd : (d : ℝ) ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at h2
      linarith
    rw [hc i j hij, welchBound, ← Real.sqrt_sq (hc i j hij ▸ norm_nonneg _ : 0 ≤ c)]
    congr 1
    rw [eq_div_iff (mul_ne_zero hd (by linarith))]
    linear_combination h2
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact Subsingleton.elim _ _
    · rw [ha, ← hn, mul_div_cancel_left₀ _ (by exact_mod_cast hd.ne')]

/-- Reindexing the columns of an equiangular tight frame gives an equiangular tight frame. -/
@[category API, AMS 5 15 42]
theorem IsEquiangularTightFrame.reindex {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {F : Matrix (Fin d) ι ℂ} (hF : IsEquiangularTightFrame F) (e : κ ≃ ι) :
    IsEquiangularTightFrame (F.submatrix id e) := by
  have hG : (F.submatrix id e)ᴴ * F.submatrix id e = (Fᴴ * F).submatrix e e := by
    ext i j
    simp [Matrix.mul_apply]
  refine ⟨fun i => ?_, fun i j hij => ?_, ?_⟩
  · rw [hG, submatrix_apply, hF.unit]
  · rw [hG, submatrix_apply, hF.equiangular _ _ (e.injective.ne hij), Fintype.card_congr e]
  · rw [Fintype.card_congr e, ← hF.tight]
    ext i j
    simpa [Matrix.mul_apply] using e.sum_comp fun k => F i k * star (F j k)

/--
Two copies of the standard basis of $\mathbb{C}^d$ form a tight frame of unit vectors. It is
equiangular only for $d \le 1$. For $d = 1$ it is the frame $(1 \; 1)$ of size $1 \times 2$.
-/
@[category test, AMS 5 15 42]
theorem isEquiangularTightFrame_fromCols_one_one_iff {d : ℕ} :
    IsEquiangularTightFrame (fromCols 1 1 : Matrix (Fin d) (Fin d ⊕ Fin d) ℂ) ↔ d ≤ 1 := by
  refine ⟨fun h => ?_, fun hd => ?_⟩
  · by_contra! hd
    have hd' : (1 : ℝ) < d := by exact_mod_cast hd
    have h01 := h.equiangular (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨1, hd⟩) (by simp)
    rw [Fintype.card_sum, Fintype.card_fin, ← two_mul, welchBound_two_mul (by omega)] at h01
    simp [conjTranspose_fromCols_eq_fromRows_conjTranspose] at h01
    exact (Real.sqrt_pos.2 (by linarith)).ne h01
  · interval_cases d
    · exact ⟨fun i => isEmptyElim i, fun i => isEmptyElim i, Subsingleton.elim _ _⟩
    · refine ⟨fun i => ?_, fun i j hij => ?_, ?_⟩
      · rcases i with i | i <;> fin_cases i <;> simp [Matrix.mul_apply]
      · rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, welchBound] at hij ⊢ <;> norm_num
      · ext i j
        fin_cases i
        fin_cases j
        norm_num [Matrix.mul_apply]

/--
There is an equiangular tight frame of size $2 \times 4$. Its columns are $(1, 0)$ and
$(1, \sqrt{2} \omega^k) / \sqrt{3}$ for $k = 0, 1, 2$, where $\omega = e^{2 \pi i / 3}$.
-/
@[category test, AMS 5 15 42]
theorem exists_etf_two_four : ∃ F : Matrix (Fin 2) (Fin 4) ℂ, IsEquiangularTightFrame F := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r ^ 2 = 1 / 3 := ⟨_, Real.sq_sqrt (by norm_num)⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s ^ 2 = 2 / 3 := ⟨_, Real.sq_sqrt (by norm_num)⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t ^ 2 = 3 := ⟨_, Real.sq_sqrt (by norm_num)⟩
  refine ⟨!![1, r, r, r; 0, s, s * ⟨-1 / 2, t / 2⟩, s * ⟨-1 / 2, -t / 2⟩], fun i => ?_,
    fun i j hij => ?_, ?_⟩
  · fin_cases i <;> simp [Matrix.mul_apply, Complex.ext_iff, Fin.sum_univ_two] <;> grind
  · rw [Complex.norm_def, welchBound]
    congr 1
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Complex.normSq_apply, Fin.sum_univ_two] at hij ⊢ <;> grind
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Complex.ext_iff, Fin.sum_univ_four] <;> grind

/--
There is an equiangular tight frame of size $2 \times 4$ with two circulant blocks. Their first
columns are $(p + i q, p - i q) / 2$ and $(q + p, q - p) / 2$, where $p^2 = 1 + 1 / \sqrt{3}$ and
$q^2 = 1 - 1 / \sqrt{3}$. See also [IJM24], Example 30.
-/
@[category test, AMS 5 15 42]
theorem exists_two_circulant_etf_two_four :
    ∃ x y : Fin 2 → ℂ, IsEquiangularTightFrame (fromCols (circulant x) (circulant y)) := by
  obtain ⟨t, ht0, ht⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ^ 2 = 1 / 3 :=
    ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (by norm_num)⟩
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p ^ 2 = 1 + t := ⟨_, Real.sq_sqrt (by linarith)⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q ^ 2 = 1 - t := ⟨_, Real.sq_sqrt (by nlinarith)⟩
  refine ⟨![⟨p / 2, q / 2⟩, ⟨p / 2, -q / 2⟩], ![⟨(q + p) / 2, 0⟩, ⟨(q - p) / 2, 0⟩],
    fun i => ?_, fun i j hij => ?_, ?_⟩
  · rcases i with i | i <;> fin_cases i <;>
      simp [Matrix.mul_apply, Complex.ext_iff, Fin.sum_univ_two] <;> grind
  · rw [Complex.norm_def, welchBound]
    congr 1
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Complex.normSq_apply, Fin.sum_univ_two] at hij ⊢ <;> grind
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Complex.ext_iff, Fin.sum_univ_two] <;> grind

/-- In each dimension, the medium $d \times 2d$ conjecture implies the weak one. -/
@[category test, AMS 5 15 42]
theorem exists_etf_two_mul_of_two_circulant {d : ℕ}
    (h : ∃ x y : Fin d → ℂ, IsEquiangularTightFrame (fromCols (circulant x) (circulant y))) :
    ∃ F : Matrix (Fin d) (Fin (2 * d)) ℂ, IsEquiangularTightFrame F := by
  obtain ⟨x, y, h⟩ := h
  exact ⟨_, h.reindex ((finCongr (two_mul d)).trans finSumFinEquiv.symm)⟩

/--
**Fallon–Iverson conjecture** ([FI25], Conjecture 4). For every $d$ there exists a complex
equiangular tight frame of size $d \times 2d$. In other words, the Welch bound gives the optimal
coherence of $2d$ lines in $\mathbb{C}^d$.

This is the weak $d \times 2d$ conjecture in [IJM24]. It is still a conjecture in [Gla26].
-/
@[category research open, AMS 5 15 42]
theorem exists_etf_two_mul (d : ℕ) (hd : 0 < d) :
    ∃ F : Matrix (Fin d) (Fin (2 * d)) ℂ, IsEquiangularTightFrame F := by
  sorry

/--
**Medium $d \times 2d$ conjecture** ([IJM24], Conjecture 20). For every $d$ there exists an
equiangular tight frame of size $d \times 2d$ that consists of two circulant blocks of size
$d \times d$.
-/
@[category research open, AMS 5 15 42]
theorem exists_etf_two_mul.variants.two_circulant (d : ℕ) (hd : 0 < d) :
    ∃ x y : Fin d → ℂ, IsEquiangularTightFrame (fromCols (circulant x) (circulant y)) := by
  sorry

/--
**Strong $d \times 2d$ conjecture** ([IJM24], Conjecture 34). For every $d \ne 4$ there is a real
smooth submanifold $M \subseteq (\mathbb{C}^d)^2$ of dimension $\lceil 3d/2 \rceil$ such that for
every $(x, y) \in M$ the circulant matrices with first columns $x$ and $y$ form an equiangular
tight frame of size $d \times 2d$. It is proved for all $d \le 165$ with $d \ne 4$ ([IJM24],
Theorem 35).

Here $M$ is the image of a smooth embedding of $\mathbb{R}^{\lceil 3d/2 \rceil}$. This is no
restriction, since every nonempty submanifold of this dimension contains such an image.
-/
@[category research open, AMS 5 15 42]
theorem exists_etf_two_mul.variants.two_circulant_manifold (d : ℕ) (hd : 0 < d) (hd4 : d ≠ 4) :
    ∃ f : EuclideanSpace ℝ (Fin ⌈(3 * d / 2 : ℚ)⌉₊) → (Fin d → ℂ) × (Fin d → ℂ),
      IsSmoothEmbedding (𝓡 ⌈(3 * d / 2 : ℚ)⌉₊) 𝓘(ℝ, (Fin d → ℂ) × (Fin d → ℂ)) ∞ f ∧
      ∀ p, IsEquiangularTightFrame (fromCols (circulant (f p).1) (circulant (f p).2)) := by
  sorry

/--
The medium $d \times 2d$ conjecture holds for all $d \le 165$. For $d \ne 4$ this follows from
[IJM24], Theorem 35, which has a computer-assisted proof. For $d = 4$ it follows from [IJM24],
Theorem 28.
-/
@[category research solved, AMS 5 15 42]
theorem exists_etf_two_mul.variants.two_circulant_le_165 (d : ℕ) (hd : 0 < d) (hd' : d ≤ 165) :
    ∃ x y : Fin d → ℂ, IsEquiangularTightFrame (fromCols (circulant x) (circulant y)) := by
  sorry

/--
If there is a skew Hadamard matrix of order $d + 1$, then there is an equiangular tight frame of
size $d \times 2d$ ([FI25], Theorem 2). A skew Hadamard matrix is a Hadamard matrix $H = C + I$
with $C^\top = -C$.
-/
@[category research solved, AMS 5 15 42]
theorem exists_etf_two_mul.variants.skew_hadamard (d : ℕ) (hd : 0 < d)
    (H : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) (hH : H.IsHadamard)
    (hskew : (H - 1)ᵀ = -(H - 1)) :
    ∃ F : Matrix (Fin d) (Fin (2 * d)) ℂ, IsEquiangularTightFrame F := by
  sorry

end Arxiv.«2312.09975»
