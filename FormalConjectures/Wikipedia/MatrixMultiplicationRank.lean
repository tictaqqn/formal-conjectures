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
# The rank of $3 \times 3$ matrix multiplication

A *bilinear algorithm* with $r$ products for $n \times n$ matrices over a commutative ring $K$
consists of linear forms $f_1, \dots, f_r$ and $g_1, \dots, g_r$ on $K^{n \times n}$ and matrices
$W_1, \dots, W_r$ with $AB = \sum_t f_t(A) g_t(B) W_t$ for all $A$ and $B$. It does not use that
the entries of $A$ and $B$ commute, so it can be applied to blocks of matrices. The least such
$r$ is the *rank* of $n \times n$ matrix multiplication over $K$. It is the tensor rank of the
matrix multiplication tensor [Wiki].

For $2 \times 2$ matrices over a field the rank is $7$: Strassen's algorithm uses $7$ products
[Str69], and $7$ products are necessary [HK71, Win71, AS81]. For $3 \times 3$ matrices,
Laderman's algorithm uses $23$ products over every commutative ring [Lad76]. Bläser proved that
$19$ products are necessary over every field [Blä03]. A Lean proof that $21$ products are
necessary over every field was given in 2026 [Iv26]. Over $\mathbb{F}_2$, and for algorithms
with integer coefficients, the rank is $23$ [To26, TRR26]. Over $\mathbb{Q}$ and over
$\mathbb{C}$ it is unknown [To26, Section 10].

The *border rank* of $n \times n$ matrix multiplication over $\mathbb{C}$ is the least $r$ such
that $AB$ is a limit of bilinear algorithms with $r$ products. For $3 \times 3$ matrices it lies
between $17$ [CHL23] and $20$ [Smi13], and its exact value is unknown [AL26, Section 1].

*References:*
- [Wiki] *Computational complexity of matrix multiplication*, Wikipedia, section "Minimizing
  number of multiplications",
  [link](https://en.wikipedia.org/wiki/Computational_complexity_of_matrix_multiplication).
- [Str69] V. Strassen, *Gaussian elimination is not optimal*, Numer. Math. 13 (1969), 354–356.
- [HK71] J. E. Hopcroft and L. R. Kerr, *On minimizing the number of multiplications necessary for
  matrix multiplication*, SIAM J. Appl. Math. 20 (1971), 30–36.
- [Win71] S. Winograd, *On multiplication of $2 \times 2$ matrices*, Linear Algebra Appl. 4 (1971),
  381–388.
- [Lad76] J. D. Laderman, *A noncommutative algorithm for multiplying $3 \times 3$ matrices using
  $23$ multiplications*, Bull. Amer. Math. Soc. 82 (1976), 126–128.
- [AS81] A. Alder and V. Strassen, *On the algorithmic complexity of associative algebras*,
  Theoret. Comput. Sci. 15 (1981), 201–211.
- [Blä03] M. Bläser, *On the complexity of the multiplication of matrices of small formats*,
  J. Complexity 19 (2003), 43–60.
- [Smi13] A. V. Smirnov, *The bilinear complexity and practical algorithms for matrix
  multiplication*, Comput. Math. Math. Phys. 53 (2013), 1781–1795.
- [CHL23] A. Conner, A. Harper and J. M. Landsberg, *New lower bounds for matrix multiplication
  and $\det_3$*, Forum Math. Pi 11 (2023), e17,
  [arXiv:1911.07981](https://arxiv.org/abs/1911.07981). Theorem numbers refer to the arXiv
  version.
- [AL26] J. Alman and B. Li, *Asymptotic Rank Speedup Theorems, Revisited*,
  [arXiv:2605.21738](https://arxiv.org/abs/2605.21738) (2026).
- [Iv26] A. Ivanov, *A lower bound of $21$ for $3 \times 3$ matrix multiplication over every
  field*, Lean 4 formalization, version 0.1.1 (2026), https://doi.org/10.5281/zenodo.23324839,
  [GitHub](https://github.com/AIV5/mmrank21/releases/tag/v0.1.1).
- [To26] T. S. Tomar, *The rank of $3 \times 3$ matrix multiplication over $\mathbb{F}_2$ is
  $23$*, [arXiv:2610.11823v3](https://arxiv.org/abs/2610.11823v3) (2026).
- [TRR26] T. S. Tomar, L.-M. Rousseau and I. Rudich, *Optimal $3 \times 3$ Matrix Multiplication
  over $\mathbb{Z}$*, [arXiv:2612.19539](https://arxiv.org/abs/2612.19539) (2026).
-/

@[expose] public section

open Filter Topology

namespace MatrixMultiplicationRank

/-- `HasBilinearAlgorithm K n r` says that $n \times n$ matrices over $K$ can be multiplied by a
bilinear algorithm with $r$ products: there are linear forms $f_t, g_t$ on $K^{n \times n}$ and
matrices $W_t$, for $t < r$, with $AB = \sum_t f_t(A) g_t(B) W_t$ for all $A$ and $B$. -/
def HasBilinearAlgorithm (K : Type*) [CommRing K] (n r : ℕ) : Prop :=
  ∃ (f g : Fin r → Matrix (Fin n) (Fin n) K →ₗ[K] K) (W : Fin r → Matrix (Fin n) (Fin n) K),
    ∀ A B : Matrix (Fin n) (Fin n) K, A * B = ∑ t, (f t A * g t B) • W t

/-- The rank of $n \times n$ matrix multiplication over $K$: the least number of products in a
bilinear algorithm for $n \times n$ matrices over $K$. -/
noncomputable def rank (K : Type*) [CommRing K] (n : ℕ) : ℕ :=
  sInf {r | HasBilinearAlgorithm K n r}

/-- A bilinear algorithm whose products are indexed by a finite type `ι` gives a bilinear
algorithm with `Fintype.card ι` products. -/
@[category API, AMS 15 68]
theorem HasBilinearAlgorithm.of_fintype {K ι : Type*} [CommRing K] [Fintype ι] {n : ℕ}
    (f g : ι → Matrix (Fin n) (Fin n) K →ₗ[K] K) (W : ι → Matrix (Fin n) (Fin n) K)
    (h : ∀ A B : Matrix (Fin n) (Fin n) K, A * B = ∑ t, (f t A * g t B) • W t) :
    HasBilinearAlgorithm K n (Fintype.card ι) := by
  let e := (Fintype.equivFin ι).symm
  exact ⟨f ∘ e, g ∘ e, W ∘ e, fun A B => (h A B).trans
    (e.sum_comp fun t => (f t A * g t B) • W t).symm⟩

/-- The standard algorithm multiplies $n \times n$ matrices with $n^3$ products
$a_{ij} b_{jk}$. -/
@[category API, AMS 15 68]
theorem hasBilinearAlgorithm_cube (K : Type*) [CommRing K] (n : ℕ) :
    HasBilinearAlgorithm K n (n ^ 3) := by
  have h := HasBilinearAlgorithm.of_fintype (ι := Fin n × Fin n × Fin n)
    (fun t => Matrix.entryLinearMap K K t.1 t.2.1) (fun t => Matrix.entryLinearMap K K t.2.1 t.2.2)
    (fun t => Matrix.single t.1 t.2.2 1) fun A B => by
      ext i k
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.single_apply, ite_and]
  simpa [pow_succ, mul_assoc] using h

/-- Adding products does not hurt: an algorithm with $r$ products gives one with $s$ products
for every $s \ge r$. -/
@[category API, AMS 15 68]
theorem HasBilinearAlgorithm.mono {K : Type*} [CommRing K] {n r s : ℕ}
    (h : HasBilinearAlgorithm K n r) (hrs : r ≤ s) : HasBilinearAlgorithm K n s := by
  induction s, hrs using Nat.le_induction with
  | base => exact h
  | succ s _ ih =>
    obtain ⟨f, g, W, hfgW⟩ := ih
    exact ⟨Fin.cons 0 f, Fin.cons 0 g, Fin.cons 0 W, fun A B => by
      simp [Fin.sum_univ_succ, hfgW A B]⟩

/-- The rank is at most `r` exactly when there is a bilinear algorithm with `r` products. -/
@[category API, AMS 15 68]
theorem rank_le_iff {K : Type*} [CommRing K] {n r : ℕ} :
    rank K n ≤ r ↔ HasBilinearAlgorithm K n r :=
  ⟨fun h => HasBilinearAlgorithm.mono
    (Nat.sInf_mem (s := {s | HasBilinearAlgorithm K n s}) ⟨_, hasBilinearAlgorithm_cube K n⟩) h,
    fun h => Nat.sInf_le h⟩

/-- Over a field, every bilinear algorithm for $n \times n$ matrices uses at least $n^2$
products, because $A = A \cdot 1$ is a linear combination of the matrices $W_t$. -/
@[category API, AMS 15 68]
theorem sq_le_rank (K : Type*) [Field K] (n : ℕ) : n ^ 2 ≤ rank K n := by
  obtain ⟨f, g, W, h⟩ := (rank_le_iff (K := K) (n := n)).1 le_rfl
  have hW : Submodule.span K (Set.range W) = ⊤ := by
    refine eq_top_iff.2 fun A _ => ?_
    rw [← mul_one A, h]
    exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  simpa [Module.finrank_matrix, sq] using finrank_le_of_span_eq_top hW

/-- The product of two $0 \times 0$ matrices needs no products. -/
@[category test, AMS 15 68]
theorem rank_zero (K : Type*) [CommRing K] : rank K 0 = 0 :=
  Nat.le_zero.1 (rank_le_iff.2 ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun _ _ => Subsingleton.elim _ _⟩)

/-- The product of two $1 \times 1$ matrices over a field needs exactly one product. -/
@[category test, AMS 15 68]
theorem rank_one (K : Type*) [Field K] : rank K 1 = 1 :=
  le_antisymm (rank_le_iff.2 (by simpa using hasBilinearAlgorithm_cube K 1))
    (by simpa using sq_le_rank K 1)

/-- Strassen's algorithm multiplies $2 \times 2$ matrices over every commutative ring with
$7$ products [Str69]. -/
@[category test, AMS 15 68]
theorem hasBilinearAlgorithm_two_seven (K : Type*) [CommRing K] : HasBilinearAlgorithm K 2 7 := by
  let e : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) K →ₗ[K] K := Matrix.entryLinearMap K K
  refine ⟨![e 0 0 + e 1 1, e 1 0 + e 1 1, e 0 0, e 1 1, e 0 0 + e 0 1, e 1 0 - e 0 0,
      e 0 1 - e 1 1],
    ![e 0 0 + e 1 1, e 0 0, e 0 1 - e 1 1, e 1 0 - e 0 0, e 1 1, e 0 0 + e 0 1, e 1 0 + e 1 1],
    ![!![1, 0; 0, 1], !![0, 0; 1, -1], !![0, 1; 0, 1], !![1, 0; 1, 0], !![-1, 1; 0, 0],
      !![0, 0; 0, 1], !![1, 0; 0, 0]], fun A B => ?_⟩
  ext i k
  fin_cases i <;> fin_cases k <;> simp [e, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-- Laderman's algorithm multiplies $3 \times 3$ matrices over every commutative ring with
$23$ products [Lad76]. -/
@[category test, AMS 15 68]
theorem hasBilinearAlgorithm_three_twentyThree (K : Type*) [CommRing K] :
    HasBilinearAlgorithm K 3 23 := by
  let e : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) K →ₗ[K] K := Matrix.entryLinearMap K K
  refine ⟨![e 0 0 + e 0 1 + e 0 2 - e 1 0 - e 1 1 - e 2 1 - e 2 2, e 0 0 - e 1 0, e 1 1,
      -e 0 0 + e 1 0 + e 1 1, e 1 0 + e 1 1, e 0 0, -e 0 0 + e 2 0 + e 2 1, -e 0 0 + e 2 0,
      e 2 0 + e 2 1, e 0 0 + e 0 1 + e 0 2 - e 1 1 - e 1 2 - e 2 0 - e 2 1, e 2 1,
      -e 0 2 + e 2 1 + e 2 2, e 0 2 - e 2 2, e 0 2, e 2 1 + e 2 2, -e 0 2 + e 1 1 + e 1 2,
      e 0 2 - e 1 2, e 1 1 + e 1 2, e 0 1, e 1 2, e 1 0, e 2 0, e 2 2],
    ![e 1 1, -e 0 1 + e 1 1, -e 0 0 + e 0 1 + e 1 0 - e 1 1 - e 1 2 - e 2 0 + e 2 2,
      e 0 0 - e 0 1 + e 1 1, -e 0 0 + e 0 1, e 0 0, e 0 0 - e 0 2 + e 1 2, e 0 2 - e 1 2,
      -e 0 0 + e 0 2, e 1 2, -e 0 0 + e 0 2 + e 1 0 - e 1 1 - e 1 2 - e 2 0 + e 2 1,
      e 1 1 + e 2 0 - e 2 1, e 1 1 - e 2 1, e 2 0, -e 2 0 + e 2 1, e 1 2 + e 2 0 - e 2 2,
      e 1 2 - e 2 2, -e 2 0 + e 2 2, e 1 0, e 2 1, e 0 2, e 0 1, e 2 2],
    ![!![0, 1, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 1, 1, 0; 0, 0, 0], !![0, 0, 0; 1, 0, 0; 0, 0, 0],
      !![0, 1, 0; 1, 1, 0; 0, 0, 0], !![0, 1, 0; 0, 1, 0; 0, 0, 0], !![1, 1, 1; 1, 1, 0; 1, 0, 1],
      !![0, 0, 1; 0, 0, 0; 1, 0, 1], !![0, 0, 0; 0, 0, 0; 1, 0, 1], !![0, 0, 1; 0, 0, 0; 0, 0, 1],
      !![0, 0, 1; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 0; 1, 0, 0], !![0, 1, 0; 0, 0, 0; 1, 1, 0],
      !![0, 0, 0; 0, 0, 0; 1, 1, 0], !![1, 1, 1; 1, 0, 1; 1, 1, 0], !![0, 1, 0; 0, 0, 0; 0, 1, 0],
      !![0, 0, 1; 1, 0, 1; 0, 0, 0], !![0, 0, 0; 1, 0, 1; 0, 0, 0], !![0, 0, 1; 0, 0, 1; 0, 0, 0],
      !![1, 0, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 1, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 1; 0, 0, 0],
      !![0, 0, 0; 0, 0, 0; 0, 1, 0], !![0, 0, 0; 0, 0, 0; 0, 0, 1]], fun A B => ?_⟩
  ext i k
  fin_cases i <;> fin_cases k <;> simp [e, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-- The rank of $2 \times 2$ matrix multiplication is at most $7$, by Strassen's algorithm. -/
@[category test, AMS 15 68]
theorem rank_two_le (K : Type*) [CommRing K] : rank K 2 ≤ 7 :=
  rank_le_iff.2 (hasBilinearAlgorithm_two_seven K)

/-- The rank of $3 \times 3$ matrix multiplication is at most $23$, by Laderman's algorithm. -/
@[category test, AMS 15 68]
theorem rank_three_le (K : Type*) [CommRing K] : rank K 3 ≤ 23 :=
  rank_le_iff.2 (hasBilinearAlgorithm_three_twentyThree K)

/-- `HasApproxBilinearAlgorithm n r` says that the product of $n \times n$ complex matrices is a
limit of bilinear algorithms with $r$ products: there are linear forms $f_{m,t}, g_{m,t}$ and
matrices $W_{m,t}$, for $m \in \mathbb{N}$ and $t < r$, such that
$\sum_t f_{m,t}(A) g_{m,t}(B) W_{m,t} \to AB$ as $m \to \infty$, for all $A$ and $B$. -/
def HasApproxBilinearAlgorithm (n r : ℕ) : Prop :=
  ∃ (f g : ℕ → Fin r → Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ)
    (W : ℕ → Fin r → Matrix (Fin n) (Fin n) ℂ), ∀ A B : Matrix (Fin n) (Fin n) ℂ,
      Tendsto (fun m => ∑ t, (f m t A * g m t B) • W m t) atTop (𝓝 (A * B))

/-- The border rank of $n \times n$ matrix multiplication over $\mathbb{C}$: the least $r$ such
that the product is a limit of bilinear algorithms with $r$ products. Equivalently, the matrix
multiplication tensor is a limit of tensors of rank at most $r$ [CHL23]. -/
noncomputable def borderRank (n : ℕ) : ℕ :=
  sInf {r | HasApproxBilinearAlgorithm n r}

/-- An exact bilinear algorithm is an approximate one: take the constant sequence. -/
@[category API, AMS 15 68]
theorem HasBilinearAlgorithm.approx {n r : ℕ} (h : HasBilinearAlgorithm ℂ n r) :
    HasApproxBilinearAlgorithm n r := by
  obtain ⟨f, g, W, h⟩ := h
  exact ⟨fun _ => f, fun _ => g, fun _ => W, fun A B => by rw [h A B]; exact tendsto_const_nhds⟩

/-- The border rank is at most the rank. -/
@[category API, AMS 15 68]
theorem borderRank_le_rank (n : ℕ) : borderRank n ≤ rank ℂ n :=
  Nat.sInf_le (rank_le_iff.1 le_rfl).approx

/-- The border rank of $1 \times 1$ matrix multiplication is $1$. -/
@[category test, AMS 15 68]
theorem borderRank_one : borderRank 1 = 1 := by
  refine le_antisymm ((borderRank_le_rank 1).trans (rank_one ℂ).le) (Nat.one_le_iff_ne_zero.2 ?_)
  intro h0
  have hmem : HasApproxBilinearAlgorithm 1 (borderRank 1) :=
    Nat.sInf_mem (s := {s | HasApproxBilinearAlgorithm 1 s}) ⟨_, (rank_le_iff.1 le_rfl).approx⟩
  rw [h0] at hmem
  obtain ⟨f, g, W, h⟩ := hmem
  have h1 := h 1 1
  simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_one] at h1
  exact one_ne_zero (tendsto_nhds_unique h1 tendsto_const_nhds)

/-- Adding products does not hurt: an approximate algorithm with $r$ products gives one with $s$
products for every $s \ge r$. -/
@[category API, AMS 15 68]
theorem HasApproxBilinearAlgorithm.mono {n r s : ℕ} (h : HasApproxBilinearAlgorithm n r)
    (hrs : r ≤ s) : HasApproxBilinearAlgorithm n s := by
  induction s, hrs using Nat.le_induction with
  | base => exact h
  | succ s _ ih =>
    obtain ⟨f, g, W, hfgW⟩ := ih
    exact ⟨fun m => Fin.cons 0 (f m), fun m => Fin.cons 0 (g m), fun m => Fin.cons 0 (W m),
      fun A B => by simpa [Fin.sum_univ_succ] using hfgW A B⟩

/-- The border rank of $2 \times 2$ matrix multiplication is at least $2$. With one product,
$E_{11} E_{11} = E_{11}$ and $E_{22} E_{22} = E_{22}$ would both be limits of multiples of one
matrix $W_m$, but $E_{11}$ and $E_{22}$ are linearly independent. -/
@[category test, AMS 15 68]
theorem two_le_borderRank_two : 2 ≤ borderRank 2 := by
  by_contra! hlt
  have hmem : HasApproxBilinearAlgorithm 2 (borderRank 2) :=
    Nat.sInf_mem (s := {s | HasApproxBilinearAlgorithm 2 s}) ⟨_, (rank_le_iff.1 le_rfl).approx⟩
  obtain ⟨f, g, W, h⟩ := hmem.mono (Nat.lt_succ_iff.1 hlt)
  have key (i j k : Fin 2) := tendsto_pi_nhds.1 (tendsto_pi_nhds.1
    (h (Matrix.single i i 1) (Matrix.single i i 1)) j) k
  have hlim := ((key 0 0 0).mul (key 1 1 1)).sub ((key 0 1 1).mul (key 1 0 0))
  simp only [Fin.sum_univ_one, Matrix.smul_apply, smul_eq_mul] at hlim
  have h0 : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop _ := hlim.congr fun m => by ring
  simpa using tendsto_nhds_unique tendsto_const_nhds h0

/-- The border rank of $3 \times 3$ matrix multiplication over $\mathbb{C}$ is at least $17$
[CHL23, Theorem 1.1] and at most $20$ [Smi13]. -/
@[category research solved, AMS 14 15 68]
theorem rank_complex_three.variants.border_rank_bounds :
    17 ≤ borderRank 3 ∧ borderRank 3 ≤ 20 := by
  sorry

/-- Over every field, $7$ products are necessary and sufficient for $2 \times 2$ matrices.
Strassen's algorithm uses $7$ products [Str69]. That $7$ are necessary was proved by Hopcroft and
Kerr and by Winograd [HK71, Win71]. Over every field it is the case $n = 2$ of the lower bound
$2n^2 - 1$ of Alder and Strassen [AS81]. -/
@[category research solved, AMS 15 68]
theorem rank_complex_three.variants.rank_two (K : Type*) [Field K] : rank K 2 = 7 := by
  sorry

/-- Over every field, every bilinear algorithm for $3 \times 3$ matrices uses at least $19$
products [Blä03]. -/
@[category research solved, AMS 15 68]
theorem rank_complex_three.variants.nineteen_le (K : Type*) [Field K] : 19 ≤ rank K 3 := by
  sorry

/-- Over every field, every bilinear algorithm for $3 \times 3$ matrices uses at least $21$
products. This has a Lean proof [Iv26]. It improves the bound $19$ of [Blä03]. -/
@[category research solved, AMS 15 68]
theorem rank_complex_three.variants.twentyOne_le (K : Type*) [Field K] : 21 ≤ rank K 3 := by
  sorry

/-- Over $\mathbb{F}_2$ the rank of $3 \times 3$ matrix multiplication is $23$
[To26, Theorem 1.1], [TRR26]. So Laderman's algorithm is optimal over $\mathbb{F}_2$. -/
@[category research solved, AMS 15 68]
theorem rank_complex_three.variants.zmod_two : rank (ZMod 2) 3 = 23 := by
  sorry

/-- For integer coefficients the rank of $3 \times 3$ matrix multiplication is $23$
[To26, Corollary 1.2], [TRR26]. A lower bound over $\mathbb{F}_2$ applies to algorithms with
integer coefficients, by reduction modulo $2$. -/
@[category research solved, AMS 15 68]
theorem rank_complex_three.variants.int : rank ℤ 3 = 23 := by
  sorry

/-- The border rank of $3 \times 3$ matrix multiplication over $\mathbb{C}$. -/
def rank_complex_three.variants.border_rank.answer : ℕ := sorry

/-- What is the border rank of $3 \times 3$ matrix multiplication over $\mathbb{C}$? It is at
least $17$ [CHL23, Theorem 1.1] and at most $20$ [Smi13]. Its exact value is unknown
[AL26, Section 1]. -/
@[category research open, question value, AMS 14 15 68]
theorem rank_complex_three.variants.border_rank :
    borderRank 3 = rank_complex_three.variants.border_rank.answer := by
  sorry

/-- Is Laderman's algorithm optimal over $\mathbb{C}$, that is, does every bilinear algorithm over
$\mathbb{C}$ for $3 \times 3$ matrices use at least $23$ products? Whether Laderman's $23$
multiplications are necessary has been open since 1976 [To26, Section 1]. Over $\mathbb{F}_2$ and
for integer coefficients they are, see `rank_complex_three.variants.zmod_two` and
`rank_complex_three.variants.int`. -/
@[category research open, question, AMS 15 68]
theorem rank_complex_three.variants.laderman_optimal : rank ℂ 3 = 23 := by
  sorry

/-- The rank of $3 \times 3$ matrix multiplication over $\mathbb{C}$. -/
def rank_complex_three.answer : ℕ := sorry

/-- What is the rank of $3 \times 3$ matrix multiplication over $\mathbb{C}$, that is, the least
number of products in a bilinear algorithm over $\mathbb{C}$ for $3 \times 3$ matrices? It is at
most $23$ [Lad76] and at least $19$ [Blä03]. A Lean proof of the lower bound $21$ is given in
[Iv26]. The exact value is unknown, over $\mathbb{C}$ and over $\mathbb{Q}$
[To26, Section 10], [AL26, Section 1]. -/
@[category research open, question value, AMS 15 68]
theorem rank_complex_three : rank ℂ 3 = rank_complex_three.answer := by
  sorry

end MatrixMultiplicationRank
