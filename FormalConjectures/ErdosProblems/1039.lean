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
# Erdős Problem 1039

*References:*
- [erdosproblems.com/1039](https://www.erdosproblems.com/1039)
- [EHP58] P. Erdős, F. Herzog and G. Piranian, *Metric properties of polynomials*,
  J. Analyse Math. 6 (1958), 125–148.
- [Po61] Ch. Pommerenke, *On metric properties of complex polynomials*, Michigan Math. J. 8
  (1961), 97–115.
- [KLR25] M. Krishnapur, E. Lundberg and K. Ramachandran, *On the area of polynomial
  lemniscates*, [arXiv:2503.18270](https://arxiv.org/abs/2503.18270) (2025).
-/

@[expose] public section

namespace Erdos1039

/-- The radius $\rho$ of the largest open disc contained in $\{w : \lvert\prod_i (w - z_i)\rvert < 1\}$.
-/
noncomputable def ρ {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  sSup {r : ℝ | ∃ c : ℂ, Metric.ball c r ⊆ {w : ℂ | ‖∏ i, (w - z i)‖ < 1}}

/--
Let $f(z) = \prod_{i=1}^n (z - z_i) \in \mathbb{C}[z]$ with $\lvert z_i\rvert \le 1$ for all $i$.
Let $\rho(f)$ be the radius of the largest disc contained in $\{z : \lvert f(z)\rvert < 1\}$.
Is $\rho(f) \gg 1/n$?
-/
@[category research open, question, AMS 30]
theorem erdos_1039 : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ 1) → c / n ≤ ρ z := by
  sorry

/-- Erdős, Herzog and Piranian [EHP58]: for $f(z) = z^n - 1$, $\rho(f) \le (\pi/2)/n$. Here the
$z_i$ are the $n$-th roots of unity. So $1/n$ would be the right order. -/
@[category research solved, AMS 30]
theorem erdos_1039.variants.roots_of_unity (n : ℕ) (hn : 1 ≤ n) :
    ρ (fun i : Fin n => Complex.exp (2 * Real.pi * Complex.I * i / n)) ≤ Real.pi / 2 / n := by
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
  have hn₁ : (n : ℂ) ≠ 0 := by exact_mod_cast hn₀.ne'
  have hprod (w : ℂ) : ∏ i : Fin n, (w - Complex.exp (2 * Real.pi * Complex.I * i / n)) =
      w ^ n - 1 := by
    have h := congrArg (Polynomial.eval w) (X_pow_sub_C_eq_prod
      (Complex.isPrimitiveRoot_exp n (by lia)) hn (one_pow n))
    simp_rw [← mul_div_assoc', mul_div_left_comm _ (Nat.cast _ : ℂ), Complex.exp_nat_mul]
    simpa [Polynomial.eval_prod, Finset.prod_range] using h.symm
  refine csSup_le ⟨0, 0, by simp⟩ fun r ⟨c, hc⟩ ↦ ?_
  by_contra! hr
  have key (w : ℂ) (hw : ‖w - c‖ ≤ Real.pi / 2 / n) : ‖w ^ n - 1‖ < 1 :=
    hprod w ▸ hc (mem_ball_iff_norm.2 (hw.trans_lt hr))
  obtain h | h := le_or_gt ‖c‖ 1
  · -- Rotating `c` by `± π / (2 * n)` gives two points with opposite `n`-th powers.
    have hrot (s : ℝ) (hs : |s| = Real.pi / 2 / n) :
        ‖c ^ n * Complex.exp (n * (Complex.I * s)) - 1‖ < 1 := by
      rw [Complex.exp_nat_mul, ← mul_pow]
      refine key _ ?_
      rw [← mul_sub_one, norm_mul, ← hs]
      exact (mul_le_of_le_one_left (norm_nonneg _) h).trans Real.norm_exp_I_mul_ofReal_sub_one_le
    have e : (n : ℂ) * (Complex.I * (Real.pi / 2 / n : ℝ)) = Real.pi / 2 * Complex.I := by
      push_cast; field_simp
    have h₁ := hrot (Real.pi / 2 / n) (abs_of_pos (by positivity))
    have h₂ := hrot (-(Real.pi / 2 / n)) (by rw [abs_neg, abs_of_pos (by positivity)])
    rw [e, Complex.exp_pi_div_two_mul_I] at h₁
    rw [Complex.ofReal_neg, mul_neg, mul_neg, e, Complex.exp_neg, Complex.exp_pi_div_two_mul_I,
      Complex.inv_I] at h₂
    have h₃ := norm_sub_le (1 - c ^ n * Complex.I) (c ^ n * -Complex.I - 1)
    rw [norm_sub_rev 1, show 1 - c ^ n * Complex.I - (c ^ n * -Complex.I - 1) = 2 by ring,
      Complex.norm_two] at h₃
    linarith
  · -- Moving `c` outwards by `1 / n` gives a point whose `n`-th power has norm at least `2`.
    have hc₀ : 0 < ‖c‖ := one_pos.trans h
    have h₁ := key ((1 + 1 / (n * ‖c‖) : ℝ) • c) (by
      rw [add_smul, one_smul, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp
      linarith [Real.pi_gt_three])
    have h₂ : (1 + 1 / n : ℝ) ≤ ‖(1 + 1 / (n * ‖c‖) : ℝ) • c‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp
      nlinarith
    have h₃ := one_add_mul_le_pow (a := (1 / n : ℝ)) (by linarith [one_div_pos.2 hn₀]) n
    rw [mul_one_div_cancel hn₀.ne'] at h₃
    have h₄ := (pow_le_pow_left₀ (by positivity) h₂ n).trans_eq (norm_pow _ n).symm
    linarith [norm_le_norm_sub_add (((1 + 1 / (n * ‖c‖) : ℝ) • c) ^ n) 1, norm_one (α := ℂ)]

/-- Pommerenke [Po61]: $\rho(f) \ge \frac{1}{2en^2}$. -/
@[category research solved, AMS 30]
theorem erdos_1039.variants.pommerenke (n : ℕ) (hn : 1 ≤ n) (z : Fin n → ℂ)
    (hz : ∀ i, ‖z i‖ ≤ 1) : 1 / (2 * Real.exp 1 * n ^ 2) ≤ ρ z := by
  sorry

/-- Krishnapur, Lundberg and Ramachandran [KLR25]: $\rho(f) \gg \frac{1}{n\sqrt{\log n}}$. -/
@[category research solved, AMS 30]
theorem erdos_1039.variants.klr : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ 1) → c / (n * Real.sqrt (Real.log n)) ≤ ρ z := by
  sorry

end Erdos1039
