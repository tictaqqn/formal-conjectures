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
# Open Quantum Problem 34: Algebraic nature of quantum nonlocality

A Bell experiment has $n$ parties. Party $i$ chooses a setting in a finite set $X_i$ and gets an
outcome in a finite set $A_i$. The experiment is described by its table of joint probabilities
$p(a \mid x)$, where $x$ lists the settings and $a$ the outcomes of all the parties.

* $\mathcal C_q$ (`Cq`): the tables of finite-dimensional tensor-product strategies. Party $i$
  has a space $\mathbb C^{d_i}$ and a measurement on it for each setting, and the parties share a
  state on the tensor product.
* $\mathcal C_{qa}$ (`Cqa`): the closure of $\mathcal C_q$.
* $\mathcal C_{qc}$ (`Cqc`): the tables of commuting-operator strategies. All the parties measure
  one Hilbert space of any dimension, and operators of different parties commute.

A set of tables is *semialgebraic* if, as a set of real vectors with one coordinate for each entry
of the table, it is a finite Boolean combination of sets $\{f = 0\}$ and $\{f > 0\}$ with $f$ a
real polynomial (`IsSemialgebraic`).

**Problem:** Is $\mathcal C_{qa}$ semialgebraic in every Bell scenario?

The problem page asks whether, in each scenario, finitely many polynomial inequalities
$f_1 \ge 0, \dots, f_k \ge 0$ describe $\mathcal C_{qa}$. Such a set is semialgebraic, so a
negative answer in the sense used here is also a negative answer to the page's form. A positive
answer in the sense used here does not settle the page's form.

**Answer: no.** For two binary settings for every party, $\mathcal C_{qa}$ is semialgebraic
(Tsirelson for two parties, Masanes for any number). M. Gao, Z. Ji and C. Liu answered the problem
first, in September 2026. They proved that no set between $\mathcal C_q$ and $\mathcal C_{qc}$ is
semialgebraic for two parties with four binary settings each
(`oqp_34.variants.four_binary_settings`, their Corollary S8). Their Corollary S16 extends the
nonsemialgebraicity of $\mathcal C_q$, $\mathcal C_{qa}$ and $\mathcal C_{qc}$ to two parties with
at least 4 settings and at least 2 outcomes each.

The same holds with fewer settings and more outcomes. No set between $\mathcal C_q$ and
$\mathcal C_{qc}$ is semialgebraic for two parties with 3 settings and 3 outcomes each
(`oqp_34.variants.three_settings_three_outcomes`). The same holds for any number of parties, at
least two, when every party has a nonempty finite set of settings and of outcomes and two of them
have at least 3 of each (`oqp_34.variants.many_parties`). The Palomar entry cited in the
`formal_proof` attributes proves these 3-setting statements, with the definitions of this file,
and `oqp_34` follows from them.

Strategies here use projective measurements and unit vectors. The problem page allows general
measurements (POVMs) and density operators. These give the same closure $\mathcal C_{qa}$ by
standard arguments: approximate a strategy on an infinite-dimensional tensor product by one on
finite-dimensional local subspaces, then dilate the measurements (Paulsen, Severini, Stahlke,
Todorov and Winter 2016, Section 2) and purify the state. This identification is not formalised
here.

We know of no answer for two parties with 3 settings and 2 outcomes each, or with 2 settings and 3
outcomes each. These are stated as open variants. Gao, Ji and Liu note that their result does not
establish the smallest scenario with a nonsemialgebraic quantum set.

*References:*
- Open Quantum Problems, Problem 34:
  <https://oqp.iqoqi.oeaw.ac.at/the-geometry-of-quantum-nonlocality/>
- Formal Conjectures issue #3451:
  <https://github.com/google-deepmind/formal-conjectures/issues/3451>
- B. S. Cirel'son,
  *Quantum generalizations of Bell's inequality*,
  Lett. Math. Phys. 4, 93–100 (1980).
- Ll. Masanes,
  *Extremal quantum correlations for N parties with two dichotomic observables per site*,
  [arXiv:quant-ph/0512100](https://arxiv.org/abs/quant-ph/0512100) (2005).
- N. Ozawa,
  *About the Connes embedding conjecture: algebraic approaches*,
  Jpn. J. Math. 8, 147–183 (2013),
  [arXiv:1212.1700](https://arxiv.org/abs/1212.1700), Section 20.
- V. I. Paulsen, S. Severini, D. Stahlke, I. G. Todorov and A. Winter,
  *Estimating quantum chromatic numbers*,
  J. Funct. Anal. 270, 2188–2222 (2016),
  [arXiv:1407.6918](https://arxiv.org/abs/1407.6918).
- M. Gao, Z. Ji and C. Liu,
  *Quantum Behaviors Are Not Semialgebraic*,
  [arXiv:2609.18865](https://arxiv.org/abs/2609.18865) (2026).
  Lean formalizations with their own definitions:
  <https://github.com/google-deepmind/formal-papers-2026/tree/74af66e0efa81b88015ad1a417c9749fe05e2636/arxiv/2609.18865>
  and <https://github.com/liuchliuch/nonsemialgebraic-quantum-behaviors-lean>.
-/

@[expose] public section

open scoped InnerProductSpace

noncomputable section

namespace OpenQuantumProblem34

/-! ### Tables and semialgebraic sets of tables -/

/-- A table of joint probabilities `p(a | x)` for `n` parties, where party `i` has settings `X i`
and outcomes `A i`. The type contains every real table; that the entries are probabilities comes
from membership in `Cq`, `Cqa` or `Cqc`. -/
abbrev Table {n : ℕ} (X A : Fin n → Type*) : Type _ :=
  ((i : Fin n) → X i) → ((i : Fin n) → A i) → ℝ

/-- A set of tables is semialgebraic if it is semialgebraic as a set of real vectors, with one
coordinate for each entry `(x, a)` of the table. -/
def IsSemialgebraicTables {n : ℕ} {X A : Fin n → Type*} (C : Set (Table X A)) : Prop :=
  IsSemialgebraic ((fun (p : Table X A) (q : ((i : Fin n) → X i) × ((i : Fin n) → A i)) =>
    p q.1 q.2) '' C)

/-! ### Measurements and strategies -/

/-- A projective measurement for each setting: for every setting `x` the operators `E x a` are
orthogonal projections, projections for different outcomes are orthogonal to each other, and they
sum to the identity. -/
def IsProjectiveMeasurement {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {X A : Type*} [Fintype A] (E : X → A → H →L[ℂ] H) : Prop :=
  (∀ x a, IsStarProjection (E x a)) ∧ (∀ x a b, a ≠ b → E x a * E x b = 0) ∧
    ∀ x, ∑ a, E x a = 1

/-- The Born rule: `p(a | x) = Re ⟪ξ, E 0 (x 0) (a 0) ⋯ E (n-1) (x (n-1)) (a (n-1)) ξ⟫`. In `Cq`
and `Cqc` the operators of different parties commute, so their order does not matter and the
inner product is a real number in `[0, 1]`. -/
def bornTable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}
    {X A : Fin n → Type*} (E : (i : Fin n) → X i → A i → H →L[ℂ] H) (ξ : H) : Table X A :=
  fun x a => (⟪ξ, (List.ofFn fun i => E i (x i) (a i)).prod ξ⟫_ℂ).re

/-- The tensor product `ℂ^(d 0) ⊗ ⋯ ⊗ ℂ^(d (n-1))`, as the space of vectors with one coordinate
for each choice of a basis vector for every party. -/
abbrev JointSpace {n : ℕ} (d : Fin n → ℕ) : Type :=
  EuclideanSpace ℂ ((i : Fin n) → Fin (d i))

/-- Party `i`'s operator `T` acting on the joint space, with the identity on the other parties: it
applies `T` to the coordinate of party `i` and leaves the other coordinates fixed. -/
def onParty {n : ℕ} {d : Fin n → ℕ} (i : Fin n)
    (T : EuclideanSpace ℂ (Fin (d i)) →L[ℂ] EuclideanSpace ℂ (Fin (d i))) :
    JointSpace d →L[ℂ] JointSpace d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ => WithLp.toLp 2 fun p =>
        T (WithLp.toLp 2 fun k => ξ (Function.update p i k)) (p i)
      map_add' := fun ξ η => by
        ext p; exact congrFun (congrArg WithLp.ofLp (map_add T
          (WithLp.toLp 2 fun k => ξ (Function.update p i k))
          (WithLp.toLp 2 fun k => η (Function.update p i k)))) (p i)
      map_smul' := fun c ξ => by
        ext p; exact congrFun (congrArg WithLp.ofLp (map_smul T c
          (WithLp.toLp 2 fun k => ξ (Function.update p i k)))) (p i) }

section Sets

variable {n : ℕ} (X A : Fin n → Type*) [∀ i, Fintype (A i)]

/-- $\mathcal C_q$: party `i` has a space `ℂ^(d i)` of some finite dimension `d i ≥ 1` and a
projective measurement on it for each setting, and the parties share a unit vector in the tensor
product. -/
def Cq : Set (Table X A) :=
  {p | ∃ d : Fin n → ℕ, (∀ i, 1 ≤ d i) ∧
    ∃ (E : (i : Fin n) → X i → A i →
        EuclideanSpace ℂ (Fin (d i)) →L[ℂ] EuclideanSpace ℂ (Fin (d i)))
      (ξ : JointSpace d),
      (∀ i, IsProjectiveMeasurement (E i)) ∧ ‖ξ‖ = 1 ∧
      p = bornTable (fun i x a => onParty i (E i x a)) ξ}

/-- $\mathcal C_{qa}$: the closure of $\mathcal C_q$, in the space of all tables. -/
def Cqa : Set (Table X A) := closure (Cq X A)

/-- $\mathcal C_{qc}$: all the parties measure one Hilbert space, of any dimension. Each party has
a projective measurement for each setting, operators of different parties commute, and the state
is a unit vector. (The space is in `Type`. For finitely many settings this is no restriction,
because the closed span of the vectors that the operators make from `ξ` is separable.) -/
def Cqc : Set (Table X A) :=
  {p | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (E : (i : Fin n) → X i → A i → H →L[ℂ] H) (ξ : H),
      (∀ i, IsProjectiveMeasurement (E i)) ∧
      (∀ i j, i ≠ j → ∀ x y a b, E i x a * E j y b = E j y b * E i x a) ∧
      ‖ξ‖ = 1 ∧ p = bornTable E ξ}

end Sets

/-! ### The problem -/

/-- **Open Quantum Problem 34.** Is the closure $\mathcal C_{qa}$ of the set of quantum tables
semialgebraic in every Bell scenario? No (Gao, Ji and Liu 2026). It is not semialgebraic for two
parties with four binary settings each, nor for two parties with 3 settings and 3 outcomes each. -/
@[category research solved, question, AMS 14 46 81, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000059&version=1"]
theorem oqp_34 :
    ¬ ∀ (n : ℕ) (X A : Fin n → Type) [∀ i, Fintype (X i)] [∀ i, Fintype (A i)],
      IsSemialgebraicTables (Cqa X A) := by
  sorry

/-! ### Scenarios where the answer is known -/

/-- For any number of parties with two binary settings each, $\mathcal C_{qa}$ is semialgebraic
(Tsirelson 1980 for two parties, Masanes 2005 for any number). The extreme points come from
projective measurements on a pure state of qubits, and the Tarski–Seidenberg theorem gives a
semialgebraic description. This says nothing about the problem page's stricter form, a finite list
of inequalities $f_i \ge 0$. -/
@[category research solved, AMS 14 46 81]
theorem oqp_34.variants.two_binary_settings (n : ℕ) :
    IsSemialgebraicTables (Cqa (fun _ : Fin n => Fin 2) (fun _ : Fin n => Fin 2)) := by
  sorry

/-- For two parties with four binary settings each, no set of tables between $\mathcal C_q$ and
$\mathcal C_{qc}$ is semialgebraic (Gao, Ji and Liu 2026, Corollary S8). Both Lean formalizations
cited in the module docstring prove this with their own definitions. -/
@[category research solved, AMS 14 46 81]
theorem oqp_34.variants.four_binary_settings
    (C : Set (Table (fun _ : Fin 2 => Fin 4) (fun _ : Fin 2 => Fin 2)))
    (hq : Cq _ _ ⊆ C) (hqc : C ⊆ Cqc _ _) : ¬ IsSemialgebraicTables C := by
  sorry

/-- For two parties with 3 settings and 3 outcomes each, no set of tables between $\mathcal C_q$
and $\mathcal C_{qc}$ is semialgebraic. The proof follows Gao, Ji and Liu, with three operators of
spectrum $\{0, 1, 2\}$ in place of their four projections. -/
@[category research solved, AMS 14 46 81, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000059&version=1"]
theorem oqp_34.variants.three_settings_three_outcomes
    (C : Set (Table (fun _ : Fin 2 => Fin 3) (fun _ : Fin 2 => Fin 3)))
    (hq : Cq _ _ ⊆ C) (hqc : C ⊆ Cqc _ _) : ¬ IsSemialgebraicTables C := by
  sorry

/-- For two parties with 3 settings and 3 outcomes each, $\mathcal C_{qa}$ is not
semialgebraic. -/
@[category research solved, AMS 14 46 81, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000059&version=1"]
theorem oqp_34.variants.three_settings_three_outcomes_closure :
    ¬ IsSemialgebraicTables (Cqa (fun _ : Fin 2 => Fin 3) (fun _ : Fin 2 => Fin 3)) := by
  sorry

/-- Take `m + 2` parties, each with a nonempty finite set of settings and a nonempty finite set of
outcomes. If two of them, `i` and `j`, have at least 3 settings and at least 3 outcomes each, then
no set of tables between $\mathcal C_q$ and $\mathcal C_{qc}$ is semialgebraic. -/
@[category research solved, AMS 14 46 81, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000059&version=1"]
theorem oqp_34.variants.many_parties {m : ℕ} {X A : Fin (m + 2) → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (X i)] [∀ i, Nonempty (A i)]
    {i j : Fin (m + 2)} (hij : i ≠ j)
    (hXi : 3 ≤ Fintype.card (X i)) (hXj : 3 ≤ Fintype.card (X j))
    (hAi : 3 ≤ Fintype.card (A i)) (hAj : 3 ≤ Fintype.card (A j))
    (C : Set (Table X A)) (hq : Cq X A ⊆ C) (hqc : C ⊆ Cqc X A) :
    ¬ IsSemialgebraicTables C := by
  sorry

/-- In the situation of `oqp_34.variants.many_parties`, with the sets of settings and outcomes in
`Type`, $\mathcal C_{qa}$ is not semialgebraic. -/
@[category research solved, AMS 14 46 81, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000059&version=1"]
theorem oqp_34.variants.many_parties_closure {m : ℕ} {X A : Fin (m + 2) → Type}
    [∀ i, Fintype (X i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (X i)] [∀ i, Nonempty (A i)]
    {i j : Fin (m + 2)} (hij : i ≠ j)
    (hXi : 3 ≤ Fintype.card (X i)) (hXj : 3 ≤ Fintype.card (X j))
    (hAi : 3 ≤ Fintype.card (A i)) (hAj : 3 ≤ Fintype.card (A j)) :
    ¬ IsSemialgebraicTables (Cqa X A) := by
  sorry

/-! ### Open scenarios -/

/-- Is $\mathcal C_{qa}$ semialgebraic for two parties with 3 settings and 2 outcomes each? -/
@[category research open, question, AMS 14 46 81]
theorem oqp_34.variants.three_settings_two_outcomes :
    IsSemialgebraicTables (Cqa (fun _ : Fin 2 => Fin 3) (fun _ : Fin 2 => Fin 2)) := by
  sorry

/-- Is $\mathcal C_{qa}$ semialgebraic for two parties with 2 settings and 3 outcomes each? -/
@[category research open, question, AMS 14 46 81]
theorem oqp_34.variants.two_settings_three_outcomes :
    IsSemialgebraicTables (Cqa (fun _ : Fin 2 => Fin 2) (fun _ : Fin 2 => Fin 3)) := by
  sorry

/-! ### Tests -/

section Tests

/-- $\mathcal C_q$ is contained in its closure $\mathcal C_{qa}$. -/
@[category test, AMS 46 81]
theorem cq_subset_cqa {n : ℕ} (X A : Fin n → Type*) [∀ i, Fintype (A i)] :
    Cq X A ⊆ Cqa X A :=
  subset_closure

/-- The coordinates of `onParty i T ξ`, in terms of the matrix entries of `T`. -/
@[category API, AMS 46 81]
theorem onParty_apply {n : ℕ} {d : Fin n → ℕ} (i : Fin n)
    (T : EuclideanSpace ℂ (Fin (d i)) →L[ℂ] EuclideanSpace ℂ (Fin (d i))) (ξ : JointSpace d)
    (p : (i : Fin n) → Fin (d i)) :
    onParty i T ξ p = ∑ k, ξ (Function.update p i k) * T (EuclideanSpace.single k 1) (p i) := by
  have h : (WithLp.toLp 2 fun k => ξ (Function.update p i k)) =
      ∑ k, ξ (Function.update p i k) • EuclideanSpace.single k (1 : ℂ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  change T (WithLp.toLp 2 fun k => ξ (Function.update p i k)) (p i) = _
  rw [h]; simp

/-- `onParty i` is multiplicative. -/
@[category API, AMS 46 81]
theorem onParty_mul {n : ℕ} {d : Fin n → ℕ} (i : Fin n)
    (S T : EuclideanSpace ℂ (Fin (d i)) →L[ℂ] EuclideanSpace ℂ (Fin (d i))) :
    onParty i S * onParty i T = onParty i (S * T) := by
  ext ξ p
  simp [onParty]

/-- Operators of different parties commute. -/
@[category API, AMS 46 81]
theorem onParty_comm {n : ℕ} {d : Fin n → ℕ} {i j : Fin n} (h : i ≠ j)
    (S : EuclideanSpace ℂ (Fin (d i)) →L[ℂ] EuclideanSpace ℂ (Fin (d i)))
    (T : EuclideanSpace ℂ (Fin (d j)) →L[ℂ] EuclideanSpace ℂ (Fin (d j))) :
    onParty i S * onParty j T = onParty j T * onParty i S := by
  ext ξ p
  simp only [mul_apply_eq_comp, onParty_apply, Finset.sum_mul, Function.update_of_ne h,
    Function.update_of_ne h.symm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Function.update_comm h, mul_right_comm]

/-- `onParty i` preserves self-adjoint operators. -/
@[category API, AMS 46 81]
theorem isSelfAdjoint_onParty {n : ℕ} {d : Fin n → ℕ} (i : Fin n)
    {T : EuclideanSpace ℂ (Fin (d i)) →L[ℂ] EuclideanSpace ℂ (Fin (d i))}
    (hT : IsSelfAdjoint T) : IsSelfAdjoint (onParty i T) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at hT ⊢
  have hent : ∀ k l, starRingEnd ℂ (T (EuclideanSpace.single k 1) l) =
      T (EuclideanSpace.single l 1) k := fun k l => by
    simpa [PiLp.inner_apply, Pi.single_apply] using
      hT (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)
  intro ξ η
  simp only [PiLp.inner_apply, ContinuousLinearMap.coe_coe, onParty_apply, RCLike.inner_apply,
    map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, hent, ← Fintype.sum_prod_type']
  -- Exchange the coordinate of party `i` with the summation index of the matrix product.
  refine Finset.sum_nbij' (fun q => (Function.update q.1 i q.2, q.1 i))
    (fun q => (Function.update q.1 i q.2, q.1 i)) ?_ ?_ ?_ ?_ ?_ <;> simp
  intros; ring

/-- $\mathcal C_q$ is contained in $\mathcal C_{qc}$, so the hypotheses `Cq ⊆ C` and `C ⊆ Cqc` of
the variants can be met. -/
@[category test, AMS 46 81]
theorem cq_subset_cqc {n : ℕ} (X A : Fin n → Type*) [∀ i, Fintype (A i)] :
    Cq X A ⊆ Cqc X A := by
  rintro p ⟨d, -, E, ξ, hE, hξ, rfl⟩
  refine ⟨JointSpace d, inferInstance, inferInstance, inferInstance,
    fun i x a => onParty i (E i x a), ξ, fun i => ⟨fun x a => ⟨?_, ?_⟩, fun x a b hab => ?_,
      fun x => ?_⟩, fun i j hij x y a b => onParty_comm hij _ _, hξ, rfl⟩
  · rw [IsIdempotentElem, onParty_mul, ((hE i).1 x a).1.eq]
  · exact isSelfAdjoint_onParty i ((hE i).1 x a).2
  · rw [onParty_mul, (hE i).2.1 x a b hab]
    ext ξ p; simp [onParty]
  · ext ξ p
    simpa [onParty] using congrArg
      (fun T => T (WithLp.toLp 2 fun k => ξ (Function.update p i k)) (p i)) ((hE i).2.2 x)

/-- $\mathcal C_q$ is nonempty when there are at least two parties and every party has a setting
and an outcome, so the variants about every set between $\mathcal C_q$ and $\mathcal C_{qc}$ are
not vacuous. -/
@[category test, AMS 46 81]
theorem cq_nonempty {m : ℕ} (X A : Fin (m + 2) → Type*) [∀ i, Fintype (A i)]
    [∀ i, Nonempty (X i)] [∀ i, Nonempty (A i)] :
    (Cq X A).Nonempty := by
  classical
  -- Every party has the space `ℂ` and always gets the same outcome.
  let E : (i : Fin (m + 2)) → X i → A i →
      EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1) :=
    fun i _ a => if a = Classical.arbitrary (A i) then 1 else 0
  refine ⟨_, fun _ => 1, fun _ => le_rfl, E, EuclideanSpace.single (fun _ => 0) 1, fun i =>
    ⟨fun x a => ?_, fun x a b hab => ?_, fun x => ?_⟩, by simp, rfl⟩
  · by_cases h : a = Classical.arbitrary (A i) <;> simp [E, h]
  · by_cases h : a = Classical.arbitrary (A i)
    · simp [E, h, h ▸ hab.symm]
    · simp [E, h]
  · simp [E]

/-- The set of all tables is semialgebraic, so `IsSemialgebraicTables` is not always false. -/
@[category test, AMS 14]
theorem isSemialgebraicTables_univ {n : ℕ} (X A : Fin n → Type*) :
    IsSemialgebraicTables (Set.univ : Set (Table X A)) := by
  have h : ((fun (p : Table X A) (q : ((i : Fin n) → X i) × ((i : Fin n) → A i)) =>
      p q.1 q.2) '' Set.univ) = Set.univ :=
    Set.image_univ_of_surjective fun v => ⟨fun x a => v (x, a), rfl⟩
  rw [IsSemialgebraicTables, h]
  exact IsSemialgebraic.univ

/-- The empty set of tables is semialgebraic. -/
@[category test, AMS 14]
theorem isSemialgebraicTables_empty {n : ℕ} (X A : Fin n → Type*) :
    IsSemialgebraicTables (∅ : Set (Table X A)) := by
  rw [IsSemialgebraicTables, Set.image_empty]
  exact IsSemialgebraic.empty

end Tests

end OpenQuantumProblem34
