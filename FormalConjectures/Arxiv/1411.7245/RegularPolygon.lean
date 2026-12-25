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
# Nonnegative rank of the slack matrices of regular polygons

The *nonnegative rank* $\operatorname{rank}_+(X)$ of a nonnegative $m \times n$ matrix $X$ is the
least $r$ such that $X = W H$ for a nonnegative $m \times r$ matrix $W$ and a nonnegative
$r \times n$ matrix $H$. The *slack matrix* of a polytope has a row for each facet inequality
$\langle a_i, x \rangle \le b_i$ and a column for each vertex $v_j$. Its entries are
$b_i - \langle a_i, v_j \rangle$. Yannakakis proved that its nonnegative rank is the *extension
complexity* of the polytope. This is the least number of facets of a polytope that has a linear
projection onto the given one [VGGT16, Section 1.1].

Let $S_n$ be the slack matrix of the regular $n$-gon. Vandaele, Gillis, Glineur and Tuyttens
conjecture a formula for $\operatorname{rank}_+(S_n)$ that fits their numerical factorizations for
$n \le 78$ [VGGT16, Conjecture 2]. The formula is an upper bound for every $n$ [VGG17]. It is the
exact value for $n \le 24$ and for $n = 31, 32$ [EKS26, Table 3]. The cases $17 \le n \le 20$ rest
on computations in two unrefereed reports [EKS26, Hol26]. The report [Hol26, Section 1] also gives
the cases $43 \le n \le 48$, and a preprint claims the cases $25 \le n \le 30$ [Pet26].

The largest extension complexity over all convex $n$-gons is a different problem. It is in
`FormalConjectures/Paper/PolygonExtensionComplexity.lean`.

*References:*
* [VGGT16] A. Vandaele, N. Gillis, F. Glineur and D. Tuyttens,
  [Heuristics for exact nonnegative matrix factorization](https://arxiv.org/abs/1411.7245),
  J. Global Optim. 65 (2016), 369–400. Conjecture 2 is in Section 6.2.
* [VGG17] A. Vandaele, N. Gillis and F. Glineur,
  [On the linear extension complexity of regular n-gons](https://arxiv.org/abs/1505.08031),
  Linear Algebra Appl. 521 (2017), 217–239.
* [Hol26] S. Holden, *Exact ranks for the regular 17-, 18-, 19-, and 20-gons*, report (2026),
  https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/references/holden-nr01-2026-09-13
* [EKS26] T. Engel, T. Kalinowski and M. Schymura, *Computing lower bounds on the non-negative rank
  via SAT solvers*, [arXiv:2610.11950](https://arxiv.org/abs/2610.11950) (2026).
* [Pet26] S. Petkov, *Exact nonnegative rank of regular n-gon slack matrices for 25 ≤ n ≤ 32*,
  preprint (2026), https://github.com/SamPetkov/regular-polygon-rank
-/

@[expose] public section

open Real

namespace Arxiv.«1411.7245»

variable {ι κ : Type*}

/-- $X$ has an *exact nonnegative matrix factorization* with inner dimension $r$ if $X = W H$ for
matrices $W$ with $r$ columns and $H$ with $r$ rows whose entries are nonnegative. -/
def HasNonnegFactorization (X : Matrix ι κ ℝ) (r : ℕ) : Prop :=
  ∃ (W : Matrix ι (Fin r) ℝ) (H : Matrix (Fin r) κ ℝ),
    (∀ i k, 0 ≤ W i k) ∧ (∀ k j, 0 ≤ H k j) ∧ X = W * H

/-- The *nonnegative rank* $\operatorname{rank}_+(X)$ is the least inner dimension of an exact
nonnegative matrix factorization of $X$. If $X$ has a negative entry, then it has no such
factorization and the value is $0$. -/
noncomputable def nonnegRank (X : Matrix ι κ ℝ) : ℕ :=
  sInf {r : ℕ | HasNonnegFactorization X r}

/-- The slack matrix $S_n$ of the regular $n$-gon with vertices
$v_j = (\cos(2\pi j/n), \sin(2\pi j/n))$. Column $j$ belongs to the vertex $v_j$. Row $i$ belongs
to the edge between $v_{i-1}$ and $v_i$, with indices modulo $n$. The entry is $c_{j-i}$, where
$c_k = \cos(\pi/n) - \cos((2k+1)\pi/n)$ [VGG17, Section 2]. Another choice of the vertices, another
order of the edges or another scaling of the edge inequalities gives the same nonnegative rank. -/
noncomputable def regularPolygonSlack (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  .of fun i j ↦ cos (π / n) - cos ((2 * (j - i) + 1) * π / n)

/-- **Conjecture 2 in [VGGT16].** Let $S_n$ be the slack matrix of the regular $n$-gon. Then
$$\operatorname{rank}_+(S_n) = \begin{cases}
2k - 1 & \text{for } 2^{k-1} < n \le 2^{k-1} + 2^{k-2}, \\
2k & \text{for } 2^{k-1} + 2^{k-2} < n \le 2^k.
\end{cases}$$
The statement assumes $k \ge 2$, because the ranges for $k \le 1$ contain no $n \ge 3$. -/
@[category research open, AMS 15 52 90]
theorem nonnegRank_regularPolygonSlack (k n : ℕ) (hk : 2 ≤ k) :
    (2 ^ (k - 1) < n ∧ n ≤ 2 ^ (k - 1) + 2 ^ (k - 2) →
      nonnegRank (regularPolygonSlack n) = 2 * k - 1) ∧
    (2 ^ (k - 1) + 2 ^ (k - 2) < n ∧ n ≤ 2 ^ k →
      nonnegRank (regularPolygonSlack n) = 2 * k) := by
  sorry

/-- The conjectured value is an upper bound for $\operatorname{rank}_+(S_n)$ [VGG17, Theorem 3].
The source also allows $n = 2$. -/
@[category research solved, AMS 15 52 90]
theorem nonnegRank_regularPolygonSlack.variants.upper_bound (k n : ℕ) (hk : 2 ≤ k) :
    (2 ^ (k - 1) < n ∧ n ≤ 2 ^ (k - 1) + 2 ^ (k - 2) →
      nonnegRank (regularPolygonSlack n) ≤ 2 * k - 1) ∧
    (2 ^ (k - 1) + 2 ^ (k - 2) < n ∧ n ≤ 2 ^ k →
      nonnegRank (regularPolygonSlack n) ≤ 2 * k) := by
  sorry

/-- The conjecture holds for all $n \le 32$ except possibly for $n = 14$, $17 \le n \le 20$ and
$25 \le n \le 30$ [VGG17, Section 5]. -/
@[category research solved, AMS 15 52 90]
theorem nonnegRank_regularPolygonSlack.variants.known_cases (k n : ℕ) (hk : 2 ≤ k) (hn : n ≤ 32)
    (h₁ : n ≠ 14) (h₂ : n ∉ Set.Icc 17 20) (h₃ : n ∉ Set.Icc 25 30) :
    (2 ^ (k - 1) < n ∧ n ≤ 2 ^ (k - 1) + 2 ^ (k - 2) →
      nonnegRank (regularPolygonSlack n) = 2 * k - 1) ∧
    (2 ^ (k - 1) + 2 ^ (k - 2) < n ∧ n ≤ 2 ^ k →
      nonnegRank (regularPolygonSlack n) = 2 * k) := by
  sorry

/-- For $k \ge 2$, the number $n$ is in one of the two ranges of the conjecture if and only if
$k = \lceil \log_2 n \rceil$. So each $n \ge 3$ is in exactly one range. -/
@[category test, AMS 15 52]
theorem ranges_iff_clog_eq (k n : ℕ) (hk : 2 ≤ k) :
    (2 ^ (k - 1) < n ∧ n ≤ 2 ^ (k - 1) + 2 ^ (k - 2)) ∨
      (2 ^ (k - 1) + 2 ^ (k - 2) < n ∧ n ≤ 2 ^ k) ↔ Nat.clog 2 n = k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h₁ := Nat.clog_le_iff_le_pow one_lt_two (x := n) (y := k + 1)
  have h₂ := Nat.clog_le_iff_le_pow one_lt_two (x := n) (y := k + 2)
  have h₃ : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
  rw [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 from rfl]
  omega

/-! ### The nonnegative rank -/

/-- An exact nonnegative matrix factorization gives an upper bound for the nonnegative rank. -/
@[category API, AMS 15]
theorem nonnegRank_le {X : Matrix ι κ ℝ} {r : ℕ} (h : HasNonnegFactorization X r) :
    nonnegRank X ≤ r :=
  Nat.sInf_le h

/-- A nonnegative matrix has the trivial factorization $X = X I$. Its inner dimension is the number
of columns. -/
@[category API, AMS 15]
theorem hasNonnegFactorization_card [Fintype κ] {X : Matrix ι κ ℝ} (hX : ∀ i j, 0 ≤ X i j) :
    HasNonnegFactorization X (Fintype.card κ) := by
  classical
  refine ⟨X.submatrix id (Fintype.equivFin κ).symm,
    (1 : Matrix κ κ ℝ).submatrix (Fintype.equivFin κ).symm id, fun i k ↦ hX _ _, fun k j ↦ ?_, ?_⟩
  · rw [Matrix.submatrix_apply, Matrix.one_apply]
    split_ifs <;> simp
  · rw [Matrix.submatrix_mul_equiv, Matrix.mul_one, Matrix.submatrix_id_id]

/-- For a nonnegative matrix with finitely many columns, the minimum in the definition of the
nonnegative rank is attained. -/
@[category API, AMS 15]
theorem hasNonnegFactorization_nonnegRank [Fintype κ] {X : Matrix ι κ ℝ}
    (hX : ∀ i j, 0 ≤ X i j) : HasNonnegFactorization X (nonnegRank X) :=
  Nat.sInf_mem (s := {r | HasNonnegFactorization X r}) ⟨_, hasNonnegFactorization_card hX⟩

/-- The nonnegative rank is at most the number of columns. -/
@[category API, AMS 15]
theorem nonnegRank_le_card [Fintype κ] {X : Matrix ι κ ℝ} (hX : ∀ i j, 0 ≤ X i j) :
    nonnegRank X ≤ Fintype.card κ :=
  nonnegRank_le (hasNonnegFactorization_card hX)

/-- The nonnegative rank is at least the rank. -/
@[category API, AMS 15]
theorem rank_le_nonnegRank [Fintype κ] {X : Matrix ι κ ℝ} (hX : ∀ i j, 0 ≤ X i j) :
    X.rank ≤ nonnegRank X := by
  obtain ⟨W, H, -, -, h⟩ := hasNonnegFactorization_nonnegRank hX
  calc X.rank = (W * H).rank := congrArg Matrix.rank h
    _ ≤ W.rank := Matrix.rank_mul_le_left W H
    _ ≤ nonnegRank X := W.rank_le_card_width.trans_eq (Fintype.card_fin _)

open Finset in
/-- A weighted form of the rectangle covering bound [VGGT16, Section 1.1]. Let $w$ be a weight
function that is zero where the nonnegative matrix $X$ is zero. If every rectangle $I \times J$ on
which $X$ is positive has weight at most $c$, then the total weight is at most
$c \operatorname{rank}_+(X)$. -/
@[category API, AMS 15]
theorem sum_weight_le_nonnegRank_mul [Fintype ι] [Fintype κ] {X : Matrix ι κ ℝ}
    (hX : ∀ i j, 0 ≤ X i j) {w : ι → κ → ℕ} (hw : ∀ i j, X i j = 0 → w i j = 0) {c : ℕ}
    (hc : ∀ (I : Finset ι) (J : Finset κ), (∀ i ∈ I, ∀ j ∈ J, X i j ≠ 0) →
      ∑ i ∈ I, ∑ j ∈ J, w i j ≤ c) :
    ∑ i, ∑ j, w i j ≤ nonnegRank X * c := by
  classical
  obtain ⟨W, H, hW, hH, h⟩ := hasNonnegFactorization_nonnegRank hX
  have hXW (i j) : X i j = ∑ k, W i k * H k j := by rw [← Matrix.mul_apply, ← h]
  have key (i j) : w i j ≤ ∑ k, if W i k ≠ 0 ∧ H k j ≠ 0 then w i j else 0 := by
    by_cases h0 : X i j = 0
    · simp [hw i j h0]
    · obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero (hXW i j ▸ h0)
      refine le_trans ?_ (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ k))
      rw [ite_eq_left (mul_ne_zero_iff.mp hk)]
  calc ∑ i, ∑ j, w i j
      ≤ ∑ i, ∑ j, ∑ k, if W i k ≠ 0 ∧ H k j ≠ 0 then w i j else 0 :=
        sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ key i j
    _ = ∑ k, ∑ i with W i k ≠ 0, ∑ j with H k j ≠ 0, w i j := by
        rw [(sum_congr rfl fun i _ ↦ sum_comm).trans sum_comm]
        simp only [sum_filter, ite_and, sum_ite_irrel, sum_const_zero]
    _ ≤ ∑ _k : Fin (nonnegRank X), c := by
        refine sum_le_sum fun k _ ↦ hc _ _ fun i hi j hj ↦ ?_
        rw [mem_filter_univ] at hi hj
        rw [hXW]
        exact (sum_pos' (fun l _ ↦ mul_nonneg (hW i l) (hH l j)) ⟨k, mem_univ k,
          mul_pos ((hW i k).lt_of_ne' hi) ((hH k j).lt_of_ne' hj)⟩).ne'
    _ = nonnegRank X * c := by simp

/-! ### The slack matrix of the regular polygon -/

/-- The entry of $S_n$ in row $i$ and column $j$ is the slack of the vertex
$v_j = (\cos(2\pi j/n), \sin(2\pi j/n))$ in the inequality
$\langle a_i, x \rangle \le \cos(\pi/n)$, where
$a_i = (\cos((2i-1)\pi/n), \sin((2i-1)\pi/n))$. -/
@[category API, AMS 15 52]
theorem regularPolygonSlack_eq_sub_dotProduct (n : ℕ) (i j : Fin n) :
    regularPolygonSlack n i j = cos (π / n) -
      ![cos ((2 * i - 1) * π / n), sin ((2 * i - 1) * π / n)] ⬝ᵥ
        ![cos (2 * π * j / n), sin (2 * π * j / n)] := by
  rw [Matrix.vec2_dotProduct', ← cos_sub, regularPolygonSlack, Matrix.of_apply,
    ← cos_neg ((2 * (j - i) + 1) * π / n)]
  congr 2
  ring

/-- The matrix $S_n$ is circulant. The entry in row $i$ and column $j$ depends only on
$k = (j - i) \bmod n$. It is $2 \sin((k+1)\pi/n) \sin(k\pi/n)$ [VGG17, proof of Lemma 1]. -/
@[category API, AMS 15 52]
theorem regularPolygonSlack_eq_sin_mul_sin (n : ℕ) (i j : Fin n) :
    regularPolygonSlack n i j =
      2 * sin (((j - i : Fin n) + 1) * π / n) * sin ((j - i : Fin n) * π / n) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast i.pos.ne'
  have h : ((j - i : Fin n) : ℝ) = j - i + if i ≤ j then 0 else (n : ℝ) := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (Fin.intCast_val_sub_eq_sub_add_ite j i)
  rw [two_mul_sin_mul_sin, regularPolygonSlack, Matrix.of_apply, h]
  congr 1
  · congr 1; ring
  · split_ifs
    · congr 1; ring
    · rw [← cos_add_two_pi]
      congr 1; field_simp; ring

/-- The entries of $S_n$ are nonnegative. So all vertices satisfy all edge inequalities. -/
@[category API, AMS 15 52]
theorem regularPolygonSlack_nonneg (n : ℕ) (i j : Fin n) : 0 ≤ regularPolygonSlack n i j := by
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  have hk : ((j - i : Fin n) : ℝ) + 1 ≤ n := by exact_mod_cast (j - i).isLt
  rw [regularPolygonSlack_eq_sin_mul_sin]
  refine mul_nonneg (mul_nonneg zero_le_two ?_) ?_ <;>
    refine sin_nonneg_of_nonneg_of_le_pi (by positivity) ((div_le_iff₀ hn).2 ?_) <;>
    nlinarith [pi_pos]

/-- The zeros in row $i$ of $S_n$ are exactly at the endpoints $v_{i-1}$ and $v_i$ of the edge. The
addition $j + 1$ is modulo $n$. -/
@[category API, AMS 15 52]
theorem regularPolygonSlack_eq_zero_iff {n : ℕ} [NeZero n] (i j : Fin n) :
    regularPolygonSlack n i j = 0 ↔ j = i ∨ j + 1 = i := by
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  have h₁ : j = i ↔ ((j - i : Fin n) : ℕ) = 0 := by rw [Fin.val_eq_zero_iff, sub_eq_zero]
  have h₂ : j + 1 = i ↔ ((j - i : Fin n) : ℕ) + 1 = n := by
    rw [← sub_eq_zero, add_sub_right_comm, ← Fin.val_eq_zero_iff, Fin.val_add, Fin.val_one',
      Nat.add_mod_mod, ← Nat.dvd_iff_mod_eq_zero]
    exact ⟨fun h ↦ le_antisymm (j - i).isLt (Nat.le_of_dvd (Nat.succ_pos _) h),
      fun h ↦ h.symm.dvd⟩
  rw [regularPolygonSlack_eq_sin_mul_sin, h₁, h₂]
  generalize j - i = k
  constructor
  · contrapose!
    rintro ⟨h0, h1⟩
    have hk0 : (0 : ℝ) < (k : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    have hk1 : ((k : ℕ) : ℝ) + 1 < n := by exact_mod_cast lt_of_le_of_ne k.isLt h1
    refine (mul_pos (mul_pos two_pos ?_) ?_).ne' <;>
      refine sin_pos_of_pos_of_lt_pi (by positivity) ((div_lt_iff₀ hn).2 ?_) <;>
      nlinarith [pi_pos]
  · rintro (h | h)
    · simp [h]
    · have : ((k : ℕ) : ℝ) + 1 = n := by exact_mod_cast h
      rw [this, mul_div_cancel_left₀ _ hn.ne']
      simp

/-- For $n = 3$ the slack matrix is $3/2$ times a permutation matrix. -/
@[category test, AMS 15 52]
theorem regularPolygonSlack_three :
    regularPolygonSlack 3 = (3 / 2 : ℝ) • !![0, 1, 0; 0, 0, 1; 1, 0, 0] := by
  have h₂ : sin (2 * π / 3) = √3 / 2 := by
    rw [← sin_pi_div_three, ← sin_pi_sub]; congr 1; ring
  have h (k : Fin 3) : 2 * sin ((k + 1) * π / 3) * sin (k * π / 3) = 3 / 2 * ![0, 1, 0] k := by
    fin_cases k <;> norm_num [h₂]
    linarith [mul_self_sqrt (zero_le_three (α := ℝ))]
  ext i j
  rw [regularPolygonSlack_eq_sin_mul_sin, Nat.cast_ofNat, h]
  fin_cases i <;> fin_cases j <;> rfl

/-- For $n = 6$ the slack matrix is $\sqrt 3 / 2$ times the slack matrix of the hexagon that is
displayed in [VGG17, Section 1]. -/
@[category test, AMS 15 52]
theorem regularPolygonSlack_six :
    regularPolygonSlack 6 = (√3 / 2) • !![0, 1, 2, 2, 1, 0; 0, 0, 1, 2, 2, 1; 1, 0, 0, 1, 2, 2;
      2, 1, 0, 0, 1, 2; 2, 2, 1, 0, 0, 1; 1, 2, 2, 1, 0, 0] := by
  have h₂ : sin (2 * π / 6) = √3 / 2 := by rw [← sin_pi_div_three]; congr 1; ring
  have h₃ : sin (3 * π / 6) = 1 := by rw [← sin_pi_div_two]; congr 1; ring
  have h₄ : sin (4 * π / 6) = √3 / 2 := by rw [← h₂, ← sin_pi_sub]; congr 1; ring
  have h₅ : sin (5 * π / 6) = 1 / 2 := by rw [← sin_pi_div_six, ← sin_pi_sub]; congr 1; ring
  have h (k : Fin 6) :
      2 * sin ((k + 1) * π / 6) * sin (k * π / 6) = √3 / 2 * ![0, 1, 2, 2, 1, 0] k := by
    fin_cases k <;> norm_num [h₂, h₃, h₄, h₅] <;> ring
  ext i j
  rw [regularPolygonSlack_eq_sin_mul_sin, Nat.cast_ofNat, h]
  fin_cases i <;> fin_cases j <;> rfl

/-! ### The conjecture for small polygons -/

/-- For $3 \le n \le 5$ the nonnegative rank of $S_n$ is $n$. The conjecture gives the same values:
$2k - 1 = 3$ for $n = 3$, $2k = 4$ for $n = 4$ and $2k - 1 = 5$ for $n = 5$. -/
@[category test, AMS 15 52]
theorem nonnegRank_regularPolygonSlack_of_le_five {n : ℕ} (h₃ : 3 ≤ n) (h₅ : n ≤ 5) :
    nonnegRank (regularPolygonSlack n) = n := by
  interval_cases n
  all_goals
    refine le_antisymm (nonnegRank_le_card (regularPolygonSlack_nonneg _)) ?_
    refine (le_of_eq ?_).trans ((sum_weight_le_nonnegRank_mul (regularPolygonSlack_nonneg _)
      (w := fun i j ↦ if j = i + 1 then 1 else 0) (c := 1) ?_ ?_).trans_eq (mul_one _))
    · decide
    · simp_rw [regularPolygonSlack_eq_zero_iff]; decide
    · simp_rw [ne_eq, regularPolygonSlack_eq_zero_iff]; decide +kernel

/-- The nonnegative rank of $S_6$ is $5$. The conjecture gives the same value $2k - 1$ for $k = 3$.
The upper bound is the factorization that is displayed in [VGG17, Section 1]. -/
@[category test, AMS 15 52]
theorem nonnegRank_regularPolygonSlack_six : nonnegRank (regularPolygonSlack 6) = 5 := by
  apply le_antisymm
  · refine nonnegRank_le ⟨(√3 / 2) • !![0, 0, 0, 1, 2; 0, 1, 0, 0, 1; 0, 1, 1, 0, 0; 0, 0, 2, 1, 0;
      1, 0, 1, 0, 0; 1, 0, 0, 0, 1], !![1, 2, 1, 0, 0, 0; 0, 0, 0, 1, 2, 1; 1, 0, 0, 0, 0, 1;
      0, 1, 0, 0, 1, 0; 0, 0, 1, 1, 0, 0], fun i k ↦ mul_nonneg (by positivity) ?_,
      fun k j ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases k <;> simp
    · fin_cases k <;> fin_cases j <;> simp
    · rw [regularPolygonSlack_six, Matrix.smul_mul]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num
  · have h := sum_weight_le_nonnegRank_mul (regularPolygonSlack_nonneg 6)
      (w := fun i j ↦ ![0, 2, 1, 1, 2, 0] (j - i)) (c := 8)
      (by simp_rw [regularPolygonSlack_eq_zero_iff]; decide)
      (by simp_rw [ne_eq, regularPolygonSlack_eq_zero_iff]; decide +kernel)
    have h' : ∑ i : Fin 6, ∑ j : Fin 6, ![0, 2, 1, 1, 2, 0] (j - i) = 36 := by decide
    omega

end Arxiv.«1411.7245»
