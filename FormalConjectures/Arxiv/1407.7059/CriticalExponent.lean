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
# The critical exponent for generalized doubly nonnegative matrices

A real square matrix is *generalized doubly nonnegative* if it is entrywise nonnegative,
diagonalizable, and has nonnegative eigenvalues. If $A = S D S^{-1}$ with $D$ diagonal, then
$A^t = S D^t S^{-1}$ for every real $t > 0$. The critical exponent $\mathrm{CE}_n$ is the least
real number $m$ such that $A^t$ is generalized doubly nonnegative for every generalized doubly
nonnegative matrix $A$ of order $n$ and every $t > m$.

Han, Johnson and Paparella [HJP17] proved that $\mathrm{CE}_n$ exists, and asked whether
$\mathrm{CE}_n = 2(n-2)$. For symmetric matrices the critical exponent is $n-2$ [GKR13]. The
answer is yes for $2 \le n \le 4$. The upper bound for these $n$ is [HJP17, Theorem 3.3], and the
lower bound is proved below. An unrefereed manuscript [Col26] gives a proof of the lower bound
$\mathrm{CE}_n \ge 2(n-2)$ for all $n \ge 3$. The list [Tow26] reports an unrefereed proof of the
upper bound for $n = 5$ and records the upper bound for $n \ge 6$ as open.

*References:*
* [HJP17] X. Han, C. R. Johnson, P. Paparella, *The critical exponent for generalized doubly
  nonnegative matrices*, Linear Multilinear Algebra 65 (2017), 1035-1044,
  https://doi.org/10.1080/03081087.2016.1223009
  ([arXiv:1407.7059](https://arxiv.org/abs/1407.7059)). The numbering below is that of arXiv
  version 3.
* [GKR13] D. Guillot, A. Khare, B. Rajaratnam, *The critical exponent conjecture for powers of
  doubly nonnegative matrices*, Linear Algebra Appl. 439 (2013), 2422-2427
  ([arXiv:1303.4701](https://arxiv.org/abs/1303.4701)).
* [Col26] M. J. Colbrook, *A linear lower bound for generalized doubly nonnegative critical
  exponents*, unrefereed manuscript, 11 September 2026,
  https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/8b0d36f1269588a5d00b61bebabbb0a5d079d134/references/colbrook-matrix-functions-2026-09-11/manuscripts/MF-15.pdf
* [Tow26] A. Townsend, *Open Problems in Numerical Linear Algebra* (2026), entry MF-15, version of
  24 December 2026,
  https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/8b0d36f1269588a5d00b61bebabbb0a5d079d134/matrix-functions-and-stability/MF-15/README.md
-/

@[expose] public section

namespace Arxiv.«1407.7059»

open Matrix

/-- The generalized doubly nonnegative matrices of order $n$: the entrywise nonnegative real
matrices $A = S \operatorname{diag}(\mu_1, \dots, \mu_n) S^{-1}$ with $S$ invertible and all
$\mu_i \ge 0$. The matrix $S$ can be taken real because the eigenvalues are real. -/
def gdnMatrices (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {A | (∀ i j, 0 ≤ A i j) ∧ ∃ (S : GL (Fin n) ℝ) (μ : Fin n → ℝ),
    (∀ i, 0 ≤ μ i) ∧ A = S * diagonal μ * S⁻¹}

/-- The doubly nonnegative matrices of order $n$: the real symmetric matrices that are entrywise
nonnegative and positive semidefinite. -/
def dnMatrices (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {A | (∀ i j, 0 ≤ A i j) ∧ A.PosSemidef}

/-- `IsConventionalPower A t B` says that $B = A^t$, where $t > 0$: for some diagonalization
$A = S \operatorname{diag}(\mu_1, \dots, \mu_n) S^{-1}$ with all $\mu_i \ge 0$, the matrix $B$ is
$S \operatorname{diag}(\mu_1^t, \dots, \mu_n^t) S^{-1}$. Here $0^t = 0$. The power does not depend
on the diagonalization, by `existsUnique_isConventionalPower`. It is not the entrywise power. -/
def IsConventionalPower {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (S : GL (Fin n) ℝ) (μ : Fin n → ℝ), (∀ i, 0 ≤ μ i) ∧
    A = S * diagonal μ * S⁻¹ ∧ B = S * diagonal (fun i ↦ μ i ^ t) * S⁻¹

/-- The thresholds of a class $K$ of matrices: the real numbers $m \ge 0$ such that $A^t \in K$ for
every $A \in K$ and every $t > m$. The critical exponent of $K$ is the least threshold
[HJP17, Section 1]. The condition $m \ge 0$ is there because powers are defined only for positive
exponents. -/
def thresholds {n : ℕ} (K : Set (Matrix (Fin n) (Fin n) ℝ)) : Set ℝ :=
  {m | 0 ≤ m ∧ ∀ A ∈ K, ∀ t > m, ∀ B, IsConventionalPower A t B → B ∈ K}

/-- **Question 4.7 in [HJP17].** Is the critical exponent for generalized doubly nonnegative
matrices of order $n$ equal to $2(n-2)$ for every $n \ge 2$? The order $n = 1$ is excluded because
the critical exponent is then $0$, while $2(n-2)$ is negative. -/
@[category research open, question, AMS 15]
theorem gdn_critical_exponent :
    ∀ n : ℕ, 2 ≤ n → IsLeast (thresholds (gdnMatrices n)) (2 * (n - 2)) := by
  sorry

/-- The upper half of Question 4.7 in [HJP17]. Is $A^t$ generalized doubly nonnegative for every
generalized doubly nonnegative matrix $A$ of order $n \ge 2$ and every $t > 2(n-2)$? The answer is
yes for $n \le 4$, by `gdn_critical_exponent.variants.quadratic_upper_bound`. The lower half of the
question is `gdn_critical_exponent.variants.lower_bound`. -/
@[category research open, question, AMS 15]
theorem gdn_critical_exponent.variants.upper_bound :
    ∀ n : ℕ, 2 ≤ n → (2 * (n - 2) : ℝ) ∈ thresholds (gdnMatrices n) := by
  sorry

/-- **Question 6.1 in [HJP17].** Is the critical exponent for generalized doubly nonnegative
matrices of order $n$ an integer for every $n$? A positive answer to Question 4.7 would imply a
positive answer to this question. -/
@[category research open, question, AMS 15]
theorem gdn_critical_exponent.variants.integer :
    ∀ n : ℕ, ∃ k : ℤ, IsLeast (thresholds (gdnMatrices n)) k := by
  sorry

/-- The lower half of Question 4.7 in [HJP17]. Is the critical exponent for generalized doubly
nonnegative matrices of order $n \ge 3$ at least $2(n-2)$? An unrefereed manuscript gives a proof
[Col26, Theorem 1]. The cases $n = 3$ and $n = 4$ are proved below, see
`two_mem_lowerBounds_thresholds_gdnMatrices_three` and
`four_mem_lowerBounds_thresholds_gdnMatrices_four`. -/
@[category research open, question, AMS 15]
theorem gdn_critical_exponent.variants.lower_bound :
    ∀ n : ℕ, 3 ≤ n → (2 * (n - 2) : ℝ) ∈ lowerBounds (thresholds (gdnMatrices n)) := by
  sorry

/-- The critical exponent for generalized doubly nonnegative matrices of order $n$ is at most
$(n^2-3n+4)/2$ for odd $n$ and at most $(n^2-2n)/2$ for even $n$ [HJP17, Theorem 3.3]. For
$n = 2, 3, 4$ this bound is $2(n-2)$. -/
@[category research solved, AMS 15]
theorem gdn_critical_exponent.variants.quadratic_upper_bound (n : ℕ) :
    (if Odd n then (n ^ 2 - 3 * n + 4) / 2 else (n ^ 2 - 2 * n) / 2 : ℝ) ∈
      thresholds (gdnMatrices n) := by
  sorry

/-- The critical exponent for generalized doubly nonnegative matrices of order $3$ is $2$
[HJP17, Corollary 4.5]. -/
@[category research solved, AMS 15]
theorem gdn_critical_exponent.variants.order_three :
    IsLeast (thresholds (gdnMatrices 3)) 2 := by
  sorry

/-- **Conjecture 4.6 in [HJP17].** The critical exponent for generalized doubly nonnegative
matrices of order $4$ is $4$. The upper bound is [HJP17, Theorem 3.3]. The lower bound is proved
below in `four_mem_lowerBounds_thresholds_gdnMatrices_four`. The equality is also stated in
[Col26, Corollary 4]. -/
@[category research solved, AMS 15]
theorem gdn_critical_exponent.variants.order_four :
    IsLeast (thresholds (gdnMatrices 4)) 4 := by
  sorry

/-- The critical exponent for doubly nonnegative matrices of order $n \ge 2$ is $n - 2$
[GKR13, Corollary 2.3]. This was a conjecture of Johnson, Lins and Walch. -/
@[category research solved, AMS 15]
theorem gdn_critical_exponent.variants.symmetric (n : ℕ) (hn : 2 ≤ n) :
    IsLeast (thresholds (dnMatrices n)) (n - 2) := by
  sorry

/-- A generalized doubly nonnegative matrix has exactly one power for each exponent. In
particular, the power does not depend on the diagonalization. -/
@[category API, AMS 15]
theorem existsUnique_isConventionalPower {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ gdnMatrices n) (t : ℝ) : ∃! B, IsConventionalPower A t B := by
  obtain ⟨-, S, μ, hμ, hS⟩ := hA
  refine ⟨_, ⟨S, μ, hμ, hS, rfl⟩, ?_⟩
  rintro _ ⟨T, ν, -, hT, rfl⟩
  let P : Matrix (Fin n) (Fin n) ℝ := (T⁻¹ * S : GL (Fin n) ℝ)
  have h₁ : P * diagonal μ = diagonal ν * P := calc
    _ = ↑T⁻¹ * (S * diagonal μ * ↑S⁻¹) * S := by
      simp only [P, Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
    _ = _ := by rw [← hS, hT]; simp only [P, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]
  have h₂ : P * diagonal (fun i ↦ μ i ^ t) = diagonal (fun i ↦ ν i ^ t) * P := by
    ext i j
    have hij := congr_fun₂ h₁ i j
    rw [mul_diagonal, diagonal_mul] at hij ⊢
    by_cases hP : P i j = 0
    · simp [hP]
    · rw [mul_left_cancel₀ hP (hij.trans (mul_comm _ _)), mul_comm]
  calc _ = T * (diagonal (fun i ↦ ν i ^ t) * P) * ↑S⁻¹ := by
        simp only [P, Units.val_mul, mul_assoc, Units.mul_inv, mul_one]
    _ = _ := by rw [← h₂]; simp only [P, Units.val_mul, mul_assoc, Units.mul_inv_cancel_left]

/-- For a natural number $k$ the power with exponent $k$ is the usual matrix power $A^k$. -/
@[category API, AMS 15]
theorem isConventionalPower_natCast {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ gdnMatrices n) (k : ℕ) : IsConventionalPower A k (A ^ k) := by
  obtain ⟨-, S, μ, hμ, rfl⟩ := hA
  refine ⟨S, μ, hμ, rfl, ?_⟩
  simp only [Units.conj_pow, diagonal_pow, Real.rpow_natCast]
  rfl

/-- The powers of a generalized doubly nonnegative matrix with natural exponents are generalized
doubly nonnegative. Only non-integer exponents can fail. -/
@[category API, AMS 15]
theorem pow_mem_gdnMatrices {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ gdnMatrices n) (k : ℕ) : A ^ k ∈ gdnMatrices n := by
  obtain ⟨h₀, S, μ, hμ, hS⟩ := hA
  refine ⟨?_, S, μ ^ k, fun i ↦ pow_nonneg (hμ i) k, ?_⟩
  · induction k with
    | zero => intro i j; rw [pow_zero, Matrix.one_apply]; positivity
    | succ k ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (ih i l) (h₀ l j)
  · rw [hS, Units.conj_pow, diagonal_pow]

/-- Every doubly nonnegative matrix is generalized doubly nonnegative. In particular, it has exactly
one power for each exponent. -/
@[category API, AMS 15]
theorem dnMatrices_subset_gdnMatrices (n : ℕ) : dnMatrices n ⊆ gdnMatrices n := by
  rintro A ⟨h₀, hA⟩
  refine ⟨h₀, Unitary.toUnits hA.1.eigenvectorUnitary, hA.1.eigenvalues, hA.eigenvalues_nonneg, ?_⟩
  simpa [Unitary.conjStarAlgAut_apply] using hA.1.spectral_theorem

/-- A threshold for the generalized doubly nonnegative matrices is also a threshold for the doubly
nonnegative matrices. So the critical exponent of the larger class is at least that of the smaller
class, as noted in [HJP17, Section 4]. -/
@[category API, AMS 15]
theorem thresholds_gdnMatrices_subset_thresholds_dnMatrices (n : ℕ) :
    thresholds (gdnMatrices n) ⊆ thresholds (dnMatrices n) := by
  refine fun m hm ↦ ⟨hm.1, fun A hA t ht B hB ↦ ?_⟩
  have hG := dnMatrices_subset_gdnMatrices n hA
  refine ⟨(hm.2 A hG t ht B hB).1, ?_⟩
  let U := hA.2.1.eigenvectorUnitary
  have hU : IsConventionalPower A t (Unitary.toUnits U *
      diagonal (fun i ↦ hA.2.1.eigenvalues i ^ t) * (Unitary.toUnits U)⁻¹) :=
    ⟨Unitary.toUnits U, _, hA.2.eigenvalues_nonneg,
      by simpa [Unitary.conjStarAlgAut_apply] using hA.2.1.spectral_theorem, rfl⟩
  have hD : (diagonal (fun i ↦ hA.2.1.eigenvalues i ^ t)).PosSemidef :=
    PosSemidef.diagonal fun i ↦ Real.rpow_nonneg (hA.2.eigenvalues_nonneg i) t
  rw [(existsUnique_isConventionalPower hG t).unique hB hU]
  simpa [star_eq_conjTranspose] using hD.mul_mul_conjTranspose_same (U : Matrix (Fin n) (Fin n) ℝ)

/-- If a class of matrices has a threshold, then it has a least one. So the critical exponent
exists. -/
@[category API, AMS 15]
theorem exists_isLeast_thresholds {n : ℕ} {K : Set (Matrix (Fin n) (Fin n) ℝ)}
    (h : (thresholds K).Nonempty) : ∃ m, IsLeast (thresholds K) m := by
  refine ⟨sInf (thresholds K), ⟨le_csInf h fun _ hm ↦ hm.1, fun A hA t ht B hB ↦ ?_⟩,
    fun _ hm ↦ csInf_le ⟨0, fun _ hm ↦ hm.1⟩ hm⟩
  obtain ⟨m, hm, hmt⟩ := exists_lt_of_csInf_lt h ht
  exact hm.2 A hA t hmt B hB

/-- For order $1$ the critical exponent is $0$. So the formula $2(n-2)$ fails for $n = 1$. -/
@[category test, AMS 15]
theorem isLeast_thresholds_gdnMatrices_one : IsLeast (thresholds (gdnMatrices 1)) 0 := by
  refine ⟨⟨le_rfl, ?_⟩, fun _ hm ↦ hm.1⟩
  rintro A - t - _ ⟨S, μ, hμ, -, rfl⟩
  refine ⟨fun i j ↦ ?_, S, _, fun i ↦ Real.rpow_nonneg (hμ i) t, rfl⟩
  have h := trace_units_conj S (diagonal fun i ↦ μ i ^ t)
  rw [trace_fin_one, trace_diagonal, Fin.sum_univ_one] at h
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  exact h ▸ Real.rpow_nonneg (hμ 0) t

/-- For order $2$ the critical exponent is $0$, as in [HJP17, Table 1]. So the answer to
`gdn_critical_exponent` is yes for $n = 2$. -/
@[category test, AMS 15]
theorem isLeast_thresholds_gdnMatrices_two : IsLeast (thresholds (gdnMatrices 2)) 0 := by
  refine ⟨⟨le_rfl, ?_⟩, fun _ hm ↦ hm.1⟩
  rintro A ⟨h₀, -⟩ t ht _ ⟨S, μ, hμ, hA, rfl⟩
  refine ⟨?_, S, _, fun i ↦ Real.rpow_nonneg (hμ i) t, rfl⟩
  obtain ⟨a, b, ha, hab⟩ : ∃ a b : ℝ, 0 ≤ a ∧ ∀ i, μ i ^ t = a * μ i + b := by
    have h := sub_smul_slope (· ^ t) (μ 0) (μ 1)
    rw [smul_eq_mul, vsub_eq_sub] at h
    exact ⟨slope (· ^ t) (μ 0) (μ 1), μ 0 ^ t - slope (· ^ t) (μ 0) (μ 1) * μ 0,
      (Real.monotoneOn_rpow_Ici_of_exponent_nonneg ht.le).slope_nonneg (hμ 0) (hμ 1),
      Fin.forall_fin_two.2 ⟨by ring, by linear_combination -h⟩⟩
  have hB : S * diagonal (fun i ↦ μ i ^ t) * S⁻¹ = a • A + b • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hD : diagonal (fun i ↦ μ i ^ t) = a • diagonal μ + b • 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hab]
    rw [hD, hA, mul_add, add_mul]
    simp only [mul_smul_comm, smul_mul_assoc, mul_one, Units.mul_inv]
  have htr : A 0 0 + A 1 1 = μ 0 + μ 1 := by
    rw [← trace_fin_two, hA, trace_units_conj, trace_diagonal, Fin.sum_univ_two]
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = μ 0 * μ 1 := by
    rw [← det_fin_two, hA, det_units_conj, det_diagonal, Fin.prod_univ_two]
  have hd (i) (h : (A i i - μ 0) * (A i i - μ 1) ≤ 0) : 0 ≤ a * A i i + b := by
    by_contra! hneg
    have h0 := hneg.trans_le (hab 0 ▸ Real.rpow_nonneg (hμ 0) t)
    have h1 := hneg.trans_le (hab 1 ▸ Real.rpow_nonneg (hμ 1) t)
    nlinarith [mul_pos (sub_pos.2 h0) (sub_pos.2 h1), mul_nonneg (sq_nonneg a) (neg_nonneg.2 h)]
  have h01 := mul_nonneg (h₀ 0 1) (h₀ 1 0)
  rw [hB]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [mul_nonneg ha, h₀]
  · exact hd 0 (by linear_combination A 0 0 * htr - hdet + h01)
  · exact hd 1 (by linear_combination A 1 1 * htr - hdet + h01)

/-- The lower half of [HJP17, Corollary 4.5]. The matrix $A$ with rows $(6, 3, 0)$, $(1, 7, 3)$ and
$(3, 0, 0)$ has the eigenvalues $1$, $3$ and $9$. The last diagonal entry of $A^t$ is
$(3^t - 3)(3^t - 9) / 16$, which is negative for $1 < t < 2$. -/
@[category test, AMS 15]
theorem two_mem_lowerBounds_thresholds_gdnMatrices_three :
    2 ∈ lowerBounds (thresholds (gdnMatrices 3)) := by
  let S : GL (Fin 3) ℝ :=
    ⟨!![3, 1, 3; -5, -1, 3; 9, 1, 1],
      !![-1 / 8, 1 / 16, 3 / 16; 1, -3 / 4, -3 / 4; 1 / 8, 3 / 16, 1 / 16],
      by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three],
      by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three]⟩
  let μ : Fin 3 → ℝ := ![1, 3, 9]
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![6, 3, 0; 1, 7, 3; 3, 0, 0]
  have hμ (i) : 0 ≤ μ i := by fin_cases i <;> norm_num [μ]
  have h₀ (i j) : 0 ≤ A i j := by fin_cases i <;> fin_cases j <;> norm_num [A]
  have hA : A = S * diagonal μ * S⁻¹ := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> norm_num [A, S, μ, Units.inv_mk]
  rintro m ⟨-, hm⟩
  by_contra! h
  obtain ⟨t, ht, ht₂⟩ := exists_between (max_lt h one_lt_two)
  obtain ⟨hmt, ht₁⟩ := max_lt_iff.1 ht
  have hB := (hm A ⟨h₀, S, μ, hμ, hA⟩ t hmt _ ⟨S, μ, hμ, hA, rfl⟩).1 2 2
  have h9 : (9 : ℝ) ^ t = (3 ^ t) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num)]
    norm_num
  have h3 := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3) ht₁
  have h3' := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3) ht₂
  simp only [Matrix.mul_apply, Fin.sum_univ_three] at hB
  norm_num [S, μ, Units.inv_mk, h9] at hB h3 h3'
  nlinarith

/-- For $0 < \delta \le 1 / 3$ let $A$ be the matrix with rows $(6, 3, 0, 0)$,
$(1, 7 - 15 \delta, 3, 0)$, $(3 + 12 \delta, 32 \delta - 75 \delta^2, 2 \delta, 1)$ and
$(156 \delta^2, 371 \delta^2 - 975 \delta^3, 9 \delta + 26 \delta^2, 13 \delta)$. It is generalized
doubly nonnegative with the eigenvalues $1$, $3$, $9$ and $0$. With $x = 3^t$ the last diagonal
entry of $A^t$ is $\delta ((x - 27)(x - 81) + 195 \delta (x + 15)(x - 3)) / 144$. -/
@[category test, AMS 15]
theorem exists_mem_gdnMatrices_four {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 3) :
    ∃ A ∈ gdnMatrices 4, ∀ t > 0, ∃ B, IsConventionalPower A t B ∧ B 3 3 =
      δ * ((3 ^ t - 27) * (3 ^ t - 81) + 195 * δ * (3 ^ t + 15) * (3 ^ t - 3)) / 144 := by
  let P : Matrix (Fin 4) (Fin 4) ℝ :=
    !![3, 1, 3, -3; -5, -1, 3, 6; 9 - 25 * δ, 1 - 5 * δ, 1 + 15 * δ, -13 + 30 * δ;
      δ * (81 - 325 * δ), δ * (3 - 65 * δ), δ * (1 + 195 * δ), 9 - 130 * δ + 390 * δ ^ 2]
  let Q : Matrix (Fin 4) (Fin 4) ℝ :=
    !![-1 / 8 + 21 / 16 * δ, 1 / 16 - 3 / 2 * δ, 3 / 16 - 39 / 16 * δ, 3 / 16;
      1 - 7 / 4 * δ, -3 / 4 + 9 / 2 * δ, -3 / 4 + 13 / 4 * δ, -1 / 4;
      1 / 8 + 7 / 144 * δ, 3 / 16 - δ / 3, 1 / 16 - 13 / 144 * δ, 1 / 144;
      7 / 9 * δ, -δ / 3, -13 / 9 * δ, 1 / 9]
  have hPQ : P * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Q, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  have hE (ν : Fin 4 → ℝ) (i j) : (P * diagonal ν * Q) i j = ∑ k, P i k * ν k * Q k j := by
    simp only [Matrix.mul_apply (N := Q), mul_diagonal]
  let S : GL (Fin 4) ℝ := ⟨P, Q, hPQ, mul_eq_one_comm.1 hPQ⟩
  have hμ (i) : 0 ≤ ![(1 : ℝ), 3, 9, 0] i := by fin_cases i <;> simp
  refine ⟨P * diagonal ![1, 3, 9, 0] * Q, ⟨fun i j ↦ ?_, S, _, hμ, rfl⟩, fun t ht ↦
    ⟨P * diagonal (fun i ↦ ![1, 3, 9, 0] i ^ t) * Q, ⟨S, _, hμ, rfl, rfl⟩, ?_⟩⟩
  · have hA : P * diagonal ![1, 3, 9, 0] * Q = !![6, 3, 0, 0; 1, 7 - 15 * δ, 3, 0;
        3 + 12 * δ, δ * (32 - 75 * δ), 2 * δ, 1;
        156 * δ ^ 2, δ ^ 2 * (371 - 975 * δ), δ * (9 + 26 * δ), 13 * δ] := by
      ext i j
      rw [hE, Fin.sum_univ_four]
      fin_cases i <;> fin_cases j <;> simp [P, Q] <;> ring
    have h₁ : 0 ≤ 7 - 15 * δ := by linarith
    have h₂ : 0 ≤ 32 - 75 * δ := by linarith
    have h₃ : 0 ≤ 371 - 975 * δ := by linarith
    rw [hA]
    fin_cases i <;> fin_cases j <;> simp [h₁] <;> positivity
  · have h9 : (9 : ℝ) ^ t = (3 ^ t) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num)]
      norm_num
    rw [hE, Fin.sum_univ_four]
    simp [P, Q, h9, Real.zero_rpow ht.ne']
    ring

/-- The lower half of [HJP17, Conjecture 4.6]. For $3 < t < 4$ and small $\delta$ the last diagonal
entry in `exists_mem_gdnMatrices_four` is negative. -/
@[category test, AMS 15]
theorem four_mem_lowerBounds_thresholds_gdnMatrices_four :
    4 ∈ lowerBounds (thresholds (gdnMatrices 4)) := by
  rintro m ⟨-, hm⟩
  by_contra! h
  obtain ⟨t, ht, ht₄⟩ := exists_between (max_lt h (by norm_num : (3 : ℝ) < 4))
  obtain ⟨hmt, ht₃⟩ := max_lt_iff.1 ht
  have h3 := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3) ht₃
  have h4 := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3) ht₄
  norm_num at h3 h4
  have h34 := mul_pos (sub_pos.2 h3) (sub_pos.2 h4)
  obtain ⟨A, hA, hAt⟩ := exists_mem_gdnMatrices_four
    (δ := (3 ^ t - 27) * (81 - 3 ^ t) / 10 ^ 7) (by positivity) (by nlinarith)
  obtain ⟨B, hB, hB'⟩ := hAt t (by linarith)
  have h0 := hB' ▸ (hm A hA t hmt B hB).1 3 3
  have h5 : 0 < 1 - 195 * (((3 : ℝ) ^ t + 15) * (3 ^ t - 3)) / 10 ^ 7 := by nlinarith
  linarith [mul_pos (pow_pos h34 2) h5]

end Arxiv.«1407.7059»
