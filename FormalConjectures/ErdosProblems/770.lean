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
# Erdős Problem 770

*References:*
 - [erdosproblems.com/770](https://www.erdosproblems.com/770)
 - [Er49d] Erdös, P. "On the strong law of large numbers." Transactions of the American Mathematical
    Society 67.1 (1949): 51-56.
 - [Ma66] Matsuyama, Noboru. "On the strong law of large numbers." Tohoku Mathematical Journal,
    Second Series 18.3 (1966): 259-269.
-/

@[expose] public section

open Set ENat Filter

namespace Erdos770


/-- Let $h n$ be the minimal number such that $2 ^ n - 1, \dots, h(n) ^ n - 1$
are collectively coprime. -/
noncomputable def h (n : ℕ) : ℕ∞ := sInf {m | 2 < m ∧
  ((Finset.Icc 2 m.toNat).image fun i => (i ^ n - 1)).gcd id = 1}

/-- `n + 1` is prime iff `h n = n + 1`. This is described as 'easy to see' in [Er74b]. -/
@[category textbook, AMS 11]
theorem Nat.Prime.h_eq_add_one {n : ℕ} (hn : 2 < n) : h n = n + 1 ↔ (n + 1).Prime := by
  sorry

/-- For odd `n`, the values of `h n` form an unbounded set.
This is described as 'easy to see' in [Er74b]. -/
@[category textbook, AMS 11]
theorem erdos_770.variants.odd_h_unbounded : Unbounded (· ≤ ·) (ENat.toNat '' (h '' {n | Odd n})):= by
  intro a
  -- For a prime `p ≡ -1 [MOD 4 * a!]`, every `1 ≤ i ≤ a` is a square modulo `p`.
  obtain ⟨p, -, hp, hpq⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (q := 4 * a.factorial)
    (by positivity) isCoprime_one_left.neg_left
  have : Fact p.Prime := ⟨hp⟩
  have hd : 4 * a.factorial ∣ p + 1 := by
    have := hpq.symm.dvd
    rw [sub_neg_eq_add] at this
    exact_mod_cast this
  have h4 : 4 ∣ p + 1 := dvd_of_mul_right_dvd hd
  have hodd : Odd (p / 2) := Nat.odd_iff.2 (by omega)
  have hdvd (i : ℕ) (hi : i ∈ Finset.Icc 1 a) : p ∣ i ^ (p / 2) - 1 := by
    rw [Finset.mem_Icc] at hi
    have hb : Odd (4 * i - 1) := Nat.odd_iff.2 (by omega)
    have hmod : p ≡ 4 * i - 1 [MOD 4 * i] := Nat.ModEq.add_right_cancel' 1 <|
      (Nat.modEq_zero_iff_dvd.2 ((mul_dvd_mul_left 4 (Nat.dvd_factorial hi.1 hi.2)).trans hd)).trans
        (Nat.modEq_zero_iff_dvd.2 (by rw [Nat.sub_add_cancel (by omega)])).symm
    have hJ : jacobiSym (4 * i) (4 * i - 1) = 1 := by
      rw [jacobiSym.mod_left' (a₂ := 1) (Int.modEq_iff_dvd.2 ⟨-1, ?_⟩), jacobiSym.one_left]
      push_cast [show 1 ≤ 4 * i by omega]
      ring
    rw [jacobiSym.mul_left, jacobiSym.at_four hb, one_mul, jacobiSym.mod_right' i hb, ← hmod,
      ← jacobiSym.mod_right' i (Nat.odd_iff.2 (by omega))] at hJ
    have := legendreSym.eq_pow p i
    rw [jacobiSym.legendreSym.to_jacobiSym, hJ] at this
    rw [← CharP.cast_eq_zero_iff (ZMod p), Nat.cast_sub (Nat.one_le_pow _ _ hi.1)]
    simpa using sub_eq_zero.2 this.symm
  have hmem : h (p / 2) ∈ {m : ℕ∞ | 2 < m ∧
      ((Finset.Icc 2 m.toNat).image fun i => (i ^ (p / 2) - 1)).gcd id = 1} := by
    have h1 := Nat.one_lt_two_pow hodd.pos.ne'
    refine csInf_mem ⟨(2 ^ (p / 2) + 1 : ℕ), Nat.cast_lt.2 (by omega : 2 < _), ?_⟩
    by_contra hne
    obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hne
    simp only [ENat.toNat_natCast, Finset.dvd_gcd_iff, Finset.forall_mem_image, id,
      Finset.mem_Icc] at hrd
    have h2 := Nat.le_of_dvd (by omega) (hrd (x := 2) (by omega))
    have h3 := hrd (x := r) ⟨hr.two_le, by omega⟩
    exact hr.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_sub_iff_right (Nat.one_le_pow _ _ hr.pos)
      (dvd_pow_self r hodd.pos.ne')).1 h3))
  refine ⟨_, ⟨_, ⟨_, hodd, rfl⟩, rfl⟩, fun hle => hp.one_lt.ne' (Nat.dvd_one.1 ?_)⟩
  rw [← hmem.2, Finset.dvd_gcd_iff, Finset.forall_mem_image]
  exact fun i hi => hdvd i (Finset.Icc_subset_Icc one_le_two hle hi)


/-- For every prime `p`, does the density of integers with `h n = p` exist? -/
@[category research open, question, AMS 11]
theorem erdos_770.parts.i : ∀ p : ℕ, p.Prime → ∃ a, HasDensity {n | h n = p} a := by
  sorry

/-- Does `liminf h n = ∞`? -/
@[category research open, question, AMS 11]
theorem erdos_770.parts.ii : liminf h atTop = ⊤ := by
  sorry

/-- Is it true that if `p` is the greatest prime such that `p - 1 ∣ n` and `p > n ^ ε`, then
`h n = p`? -/
@[category research open, question, AMS 11]
theorem erdos_770.parts.iii : ∀ ε > 0, ∀ᶠ n in atTop,
    let p := sSup {m : ℕ | m.Prime ∧ m - 1 ∣ n}
    p > (n : ℝ) ^ (ε : ℝ) → h n = p := by
  sorry

/-- It is probably true that `h n = 3` for infinitely many `n`. -/
@[category research open, AMS 11]
theorem erdos_770.variants.three : {n | h n = 3}.Infinite := by
  sorry

end Erdos770
