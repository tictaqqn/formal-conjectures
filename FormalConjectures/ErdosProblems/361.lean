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
# Erdős Problem 361

*References:*
- [erdosproblems.com/361](https://www.erdosproblems.com/361)
- [Ma26] M. Matijasevick, *Forbidden subset sums in a linear range: an inverse theorem and the
  Erdős–Graham irregularity problem*, arXiv preprint (2026),
  [arXiv:2611.17205](https://arxiv.org/abs/2611.17205), with
  [Lean proofs](https://github.com/matejasevick/erdos361/tree/27f45e7f84894993c1471e952608319aebc53eee).
-/

@[expose] public section

open Filter Topology

namespace Erdos361

/--
`AvoidsSubsetSum n A` means that no subset $B \subseteq A$ has sum equal to $n$.
-/
def AvoidsSubsetSum (n : ℕ) (A : Finset ℕ) : Prop :=
  ∀ B ∈ A.powerset, n ≠ ∑ a ∈ B, a

instance (n : ℕ) (A : Finset ℕ) : Decidable (AvoidsSubsetSum n A) := by
  unfold AvoidsSubsetSum
  infer_instance

/--
The largest cardinality of a set $A \subseteq \{1, \ldots, N\}$ such that no subset of $A$
sums to $n$.
-/
def maxSubsetSumAvoidingCard (N n : ℕ) : ℕ :=
  ((Finset.Icc 1 N).powerset.filter (AvoidsSubsetSum n)).sup Finset.card

/--
For fixed $c$ and $n$, this is the size of the largest set
$A \subseteq \{1, \ldots, \lfloor cn \rfloor\}$ such that no subset of $A$ sums to $n$.
-/
noncomputable def subsetSumAvoidanceNumber (c : ℝ) (n : ℕ) : ℕ :=
  maxSubsetSumAvoidingCard ⌊c * n⌋₊ n

/--
For target $4$ and universe $\{1, 2, 3\}$, the maximum is $2$: the full set is invalid because
its subset $\{1, 3\}$ sums to $4$.
-/
@[category test, AMS 11]
theorem maxSubsetSumAvoidingCard_three_four : maxSubsetSumAvoidingCard 3 4 = 2 := by
  decide

/-- For $1 \le n \le N$ the largest cardinality is $N - \lceil n / 2 \rceil$. -/
@[category API, AMS 11]
theorem maxSubsetSumAvoidingCard_eq {N n : ℕ} (hn : 0 < n) (hN : n ≤ N) :
    maxSubsetSumAvoidingCard N n = N - (n + 1) / 2 := by
  apply le_antisymm
  · -- `A` misses `n`, and it misses `k` or `n - k` whenever `0 < 2 * k < n`.
    refine Finset.sup_le fun A hA ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_powerset] at hA
    obtain ⟨hAN, hA⟩ := hA
    have hnA : n ∉ A := fun h ↦ hA {n} (by simpa) (by simp)
    have hpair {k : ℕ} (hk : 2 * k < n) (h : k ∈ A) : n - k ∉ A := fun h' ↦
      hA {k, n - k} (by simp [Finset.insert_subset_iff, h, h'])
        (by rw [Finset.sum_pair (by omega)]; omega)
    have h0 : 0 ∉ A := fun h ↦ by simpa using hAN h
    have := Finset.card_le_card_of_injOn (s := Finset.range ((n + 1) / 2))
      (t := Finset.Icc 1 N \ A) (fun k ↦ if k ∈ insert 0 A then n - k else k)
      (fun k hk ↦ by
        simp only [Finset.coe_range, Set.mem_Iio] at hk
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · simp [hnA]; omega
        · by_cases h : k ∈ A
          · simp [h, hpair (by omega) h]; omega
          · simp [h, hk0.ne']; omega)
      (fun i hi j hj hij ↦ by
        simp only [Finset.coe_range, Set.mem_Iio] at hi hj
        dsimp only at hij
        split_ifs at hij <;> omega)
    rw [Finset.card_range, Finset.card_sdiff_of_subset hAN, Nat.card_Icc] at this
    have := Finset.card_le_card hAN
    rw [Nat.card_Icc] at this
    omega
  · -- Two distinct integers that are at least `n / 2` have a sum greater than `n`.
    have hcard : ((Finset.Icc ((n + 1) / 2) N).erase n).card = N - (n + 1) / 2 := by
      rw [Finset.card_erase_of_mem (by simp; omega), Nat.card_Icc]; omega
    rw [← hcard]
    refine Finset.le_sup (f := Finset.card) ?_
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun x hx ↦ by simp at hx ⊢; omega, fun B hB hs ↦ ?_⟩
    rw [Finset.mem_powerset] at hB
    obtain rfl | ⟨a, ha⟩ := B.eq_empty_or_nonempty
    · simp at hs; omega
    have ha' := hB ha
    rw [← Finset.add_sum_erase _ _ ha] at hs
    obtain h | ⟨b, hb⟩ := (B.erase a).eq_empty_or_nonempty
    · simp [h] at hs ha'; omega
    have hb' := hB (Finset.mem_of_mem_erase hb)
    have hle := Finset.single_le_sum (f := fun x : ℕ ↦ x) (fun _ _ ↦ Nat.zero_le _) hb
    have hne := Finset.ne_of_mem_erase hb
    simp at ha' hb' hle
    omega

def erdos_361.answer (c : ℝ) : ℕ → ℕ := sorry

/--
Let $c > 0$ and $n$ be some large integer. What is the size of the largest set
$A \subseteq \{1, \ldots, \lfloor c n \rfloor\}$ such that $n$ is not a sum of a subset of $A$?
Does this depend on $n$ in an irregular way?

The size is known for $c \ge 1$. For $0 < c < 1$ only asymptotic results are known, for some classes
of $n$ [Ma26, Theorem 1.4]. The variants below state the known answers.
-/
@[category research open, question value, AMS 11]
theorem erdos_361 (c : ℝ) (hc : 0 < c) :
    subsetSumAvoidanceNumber c = erdos_361.answer c := by
  sorry

/--
For $c \ge 1$ the size is $\lfloor c n \rfloor - \lceil n / 2 \rceil$ for every $n$
[Ma26, Theorem 1.1].
-/
@[category research solved, AMS 11]
theorem erdos_361.variants.one_le (c : ℝ) (hc : 1 ≤ c) (n : ℕ) :
    subsetSumAvoidanceNumber c n = ⌊c * n⌋₊ - (n + 1) / 2 := by
  obtain rfl | hn := n.eq_zero_or_pos
  · simp [subsetSumAvoidanceNumber, maxSubsetSumAvoidingCard]
  · exact maxSubsetSumAvoidingCard_eq hn (Nat.le_floor (le_mul_of_one_le_left n.cast_nonneg hc))

/--
For $0 < c < 1$ the size depends on $n$ in an irregular way: its ratio to $n$ does not converge
as $n \to \infty$ [Ma26, Corollary 1.5]. Matijasevick proved this in Lean.
-/
@[category research solved, AMS 11]
theorem erdos_361.variants.irregular (c : ℝ) (hc₀ : 0 < c) (hc₁ : c < 1) :
    ¬ ∃ L : ℝ, Tendsto (fun n : ℕ ↦ (subsetSumAvoidanceNumber c n : ℝ) / n) atTop (𝓝 L) := by
  sorry

end Erdos361
