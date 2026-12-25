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
# Erdős Problem 675

*References:*
- [erdosproblems.com/675](https://www.erdosproblems.com/675)
- [Er79] Erdős, Paul, *Some unconventional problems in number theory*. Math. Mag. (1979), 67-70.
- [Ho26] Ho, B. S., *A squarefree lower bound for Erdős Problem 675*.
  [PDF](https://boonsuan.github.io/erdos675_squarefree.pdf) (2026).
-/

@[expose] public section

open Asymptotics Filter

namespace Erdos675

/--
`IsTranslation A n t` says that $t \geq 1$ and, for all $1 \leq a \leq n$, $a \in A$ if and
only if $a + t \in A$.
-/
def IsTranslation (A : Set ℕ) (n t : ℕ) : Prop :=
  1 ≤ t ∧ ∀ a : ℕ, 1 ≤ a → a ≤ n → (a ∈ A ↔ a + t ∈ A)

/--
A set $A \subseteq \mathbb{N}$ has the translation property if, for every $n$, there is an
integer $t_n \geq 1$ such that, for all $1 \leq a \leq n$, $a \in A$ if and only if
$a + t_n \in A$.
-/
def HasTranslationProperty (A : Set ℕ) : Prop :=
  ∀ n : ℕ, ∃ t : ℕ, IsTranslation A n t

/--
`minTranslation A n` is the least $t_n \geq 1$ such that, for all $1 \leq a \leq n$,
$a \in A$ if and only if $a + t_n \in A$. It is `0` if there is no such $t_n$.
-/
noncomputable def minTranslation (A : Set ℕ) (n : ℕ) : ℕ :=
  sInf {t : ℕ | IsTranslation A n t}

/-- `composedOf P` is the set of positive integers all of whose prime factors lie in `P`
(a version of `Nat.factoredNumbers` for an arbitrary set `P`). It contains $1$. -/
def composedOf (P : Set ℕ) : Set ℕ :=
  {m : ℕ | 0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ∈ P}

/-- The set $\{1\}$ does not have the translation property: for $n = 1$ it would need
$1 + t \in \{1\}$ for some $t \geq 1$. -/
@[category test, AMS 11]
theorem not_hasTranslationProperty_singleton_one : ¬ HasTranslationProperty {1} := by
  intro h
  obtain ⟨t, ht1, ht⟩ := h 1
  have h1 : 1 + t ∈ ({1} : Set ℕ) := (ht 1 le_rfl le_rfl).mp (Set.mem_singleton 1)
  rw [Set.mem_singleton_iff] at h1
  omega

/-- The numbers $1, 2, 3$ are squarefree, and $t = 4$ is the least $t \geq 1$ such that
$1 + t$, $2 + t$ and $3 + t$ are all squarefree. -/
@[category test, AMS 11]
theorem minTranslation_squarefree_three : minTranslation {m : ℕ | Squarefree m} 3 = 4 := by
  refine IsLeast.csInf_eq ⟨⟨by norm_num, fun a ha1 ha3 ↦ ?_⟩, fun t ⟨ht1, ht⟩ ↦ ?_⟩
  · interval_cases a <;> simp [Nat.squarefree_iff_nodup_primeFactorsList]
  · by_contra! h
    have := ht (4 - t) (by omega) (by omega)
    interval_cases t <;> simp [Nat.squarefree_iff_nodup_primeFactorsList] at this

/-- If `P` contains every prime, then `composedOf P` is the set of all positive integers. -/
@[category test, AMS 11]
theorem composedOf_primes : composedOf {p : ℕ | p.Prime} = {m : ℕ | 0 < m} := by
  ext m
  show (0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ∈ {p : ℕ | p.Prime}) ↔ 0 < m
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ hp _ ↦ hp⟩⟩

/--
A set $A \subseteq \mathbb{N}$ has the translation property if, for every $n$, there is an
integer $t_n \geq 1$ such that, for all $1 \leq a \leq n$, $a \in A$ if and only if
$a + t_n \in A$. Does the set of sums of two squares $\{x^2 + y^2 : x, y \in \mathbb{N}\}$
have the translation property?
-/
@[category research open, question, AMS 11]
theorem erdos_675.parts.i :
    HasTranslationProperty {m : ℕ | ∃ x y : ℕ, m = x ^ 2 + y ^ 2} := by
  sorry

/--
If we partition all primes into $P\sqcup Q$, such that each set contains $\gg x/\log x$ many
primes $\leq x$ for all large $x$, then can the set of integers only divisible by primes from
$P$ have the translation property?

We read "can" as: is there such a partition for which this set (which contains $1$) has the
translation property?
-/
@[category research open, question, AMS 11]
theorem erdos_675.parts.ii :
    ∃ P : Set ℕ, P ⊆ {p : ℕ | p.Prime} ∧
      (fun x : ℕ ↦ (x : ℝ) / Real.log x) =O[atTop] (fun x ↦ ((P ∩ Set.Iic x).ncard : ℝ)) ∧
      (fun x : ℕ ↦ (x : ℝ) / Real.log x) =O[atTop]
        (fun x ↦ ((({p : ℕ | p.Prime} \ P) ∩ Set.Iic x).ncard : ℝ)) ∧
      HasTranslationProperty (composedOf P) := by
  sorry

/--
If $A$ is the set of squarefree numbers then how fast does the minimal such $t_n$ grow? Is it
true that $t_n>\exp(n^c)$ for some constant $c>0$?

We ask for the inequality for all sufficiently large $n$, since $t_1 = 1$.

Ho [Ho26] proved that the answer is yes: for every fixed $0 < c < 25/72$, $t_n > \exp(n^c)$ for
all sufficiently large $n$ (Theorem 1.2 and Corollary 3.2); see also the
[forum discussion](https://www.erdosproblems.com/forum/thread/675#post-6002).
-/
@[category research solved, question, AMS 11]
theorem erdos_675.parts.iii :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      Real.exp ((n : ℝ) ^ c) < (minTranslation {m : ℕ | Squarefree m} n : ℝ) := by
  sorry

/--
Elementary sieve theory implies that the set of squarefree numbers has the translation property
(as remarked on erdosproblems.com).
-/
@[category research solved, AMS 11]
theorem erdos_675.variants.squarefree : HasTranslationProperty {m : ℕ | Squarefree m} := by
  intro n
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * (n + 1) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = K.factorial * K.factorial := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = 4 * K * M := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = 2 * K * X := ⟨_, rfl⟩
  have hX0 : 4 * K ≤ X := hX ▸ Nat.le_mul_of_pos_right _ (hM ▸ by positivity)
  -- Primes `p ≤ K` do not matter for `t = M * (s + 1)`. Count the `s < S` that the others exclude.
  obtain ⟨s, hsS, hs⟩ : ∃ s ∈ Finset.range S, ∀ a ≤ n, ∀ p, p.Prime → K < p → p ≤ X →
      ¬ p * p ∣ a + M * (s + 1) := by
    by_contra! H
    choose! a ha p hp hKp hpX hd using H
    have hcard := Finset.card_le_card_of_injOn (s := Finset.range S)
      (t := (Finset.Ioc K X).sigma fun p => Finset.range (n + 1) ×ˢ Finset.range (S / (p * p) + 1))
      (fun s => ⟨p s, a s, s / (p s * p s)⟩) (fun s hs => ?_) fun s hs s' hs' h => ?_
    · have hsum : ∑ p ∈ Finset.Ioc K X, S / (p * p) ≤ 2 * X := by
        have hK0 : (K : ℝ) ≠ 0 := by norm_cast; omega
        rw [← Nat.cast_le (α := ℝ), Nat.cast_sum]
        calc _ ≤ ∑ p ∈ Finset.Ioc K X, (S : ℝ) * ((p : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum fun p _ => by
              simpa [sq, div_eq_mul_inv] using Nat.cast_div_le (α := ℝ) (m := S) (n := p * p)
          _ ≤ S * (K : ℝ)⁻¹ := by
            rw [← Finset.mul_sum]
            gcongr
            exact (sum_Ioc_inv_sq_le_sub (by omega) (by omega)).trans (sub_le_self _ (by simp))
          _ = _ := by rw [hS]; push_cast; field_simp
      simp only [Finset.card_range, Finset.card_sigma, Finset.card_product, ← Finset.mul_sum,
        Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc, smul_eq_mul, mul_one] at hcard
      nlinarith [Nat.sub_le X K]
    · simp [ha s hs, hKp s hs, hpX s hs, Nat.div_le_div_right (Finset.mem_range.1 hs).le]
    · simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      rw [← h1] at h3
      have hd' : p s * p s ∣ a s + M * (s' + 1) := h1 ▸ h2 ▸ hd s' hs'
      have hc := (hp s hs).coprime_factorial_of_lt (hKp s hs)
      have := (Nat.modEq_zero_iff_dvd.2 (hd s hs)).trans (Nat.modEq_zero_iff_dvd.2 hd').symm
      have := ((this.add_left_cancel' _).cancel_left_of_coprime
        (hM ▸ (hc.mul_right hc).mul_left (hc.mul_right hc))).add_right_cancel' 1
      rw [← Nat.div_add_mod s (p s * p s), ← Nat.div_add_mod s' (p s * p s), this, h3]
  refine ⟨M * (s + 1), by nlinarith, fun a ha1 han => ?_⟩
  simp only [Set.mem_ofPred_eq, Nat.squarefree_iff_prime_squarefree]
  refine forall₂_congr fun p hp => not_congr ?_
  obtain h | h := le_or_gt p K
  · have := hp.dvd_factorial.2 h
    exact (Nat.dvd_add_left (hM ▸ (mul_dvd_mul this this).mul_right _)).symm
  · refine iff_of_false (fun hd => ?_) fun hd => hs a han p hp h ?_ hd
    · nlinarith [Nat.le_of_dvd ha1 hd]
    · by_contra! hpX
      have h1 := Nat.le_of_dvd (by omega) hd
      have h2 : 2 * (M * S) = X * X := by rw [hS]; nth_rw 2 [hX]; ring
      nlinarith [Nat.mul_le_mul_left M (Finset.mem_range.1 hsS)]

open scoped Classical in
/--
Let $B \subseteq \mathbb{N}$ be a set of pairwise coprime integers with
$$\sum_{b \in B,\ b < x} \frac{1}{b} = o(\log \log x).$$
Then $A = \{n : b \nmid n \text{ for all } b \in B\}$ has the translation property.
As remarked on erdosproblems.com, this follows from Brun's sieve, and Erdős did not know what
happens if the condition on the sum is weakened or dropped.
-/
@[category research solved, AMS 11]
theorem erdos_675.variants.brun (B : Set ℕ) (hB : B.Pairwise Nat.Coprime)
    (hsum : (fun x : ℕ ↦ ∑ b ∈ Finset.range x with b ∈ B, (1 : ℝ) / (b : ℝ)) =o[atTop]
      fun x : ℕ ↦ Real.log (Real.log (x : ℝ))) :
    HasTranslationProperty {n : ℕ | ∀ b ∈ B, ¬ b ∣ n} := by
  sorry

end Erdos675
