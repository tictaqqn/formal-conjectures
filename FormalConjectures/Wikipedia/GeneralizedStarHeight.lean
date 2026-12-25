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
# The generalized star-height problem

A *generalized regular expression* over a finite alphabet is built from the empty language, the
empty word and the letters by union, concatenation, complement and Kleene star. Its *star height*
is the nesting depth of its Kleene stars. The *generalized star height* of a regular language is
the least star height of a generalized regular expression that describes it.

The languages of generalized star height $0$ are the star-free languages. The language $(aa)^*$ has
generalized star height $1$. No regular language of generalized star height greater than $1$ is
known. In 2026 it was proved that the generalized star height is always at most $2$ [Pe26]. An
earlier proof gave the bound $3$ [OAI26].

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Generalized_star-height_problem)
- [Sa09] J. Sakarovitch, *Elements of Automata Theory*, Cambridge University Press (2009), p. 171.
- [PST92] J.-E. Pin, H. Straubing and D. Thérien, *Some results on the generalized star-height
  problem*, Inform. and Comput. 101 (1992), 219–250, https://doi.org/10.1016/0890-5401(92)90063-L
- [OAI26] OpenAI, *Generalized Star Height at Most Three*, preprint (2026),
  https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Generalized-Star-Height-at-Most-Three-September-25-2026/article.pdf
- [Pe26] X. Peng, *Generalized star height at most two* (2026), with a Lean proof,
  https://github.com/Galuisss/generalized-star-height-lean/tree/5454a8513b9d76dfbb64c29dc6cb44cbfdcd1a20
-/

@[expose] public section

open scoped Computability

namespace GeneralizedStarHeight

variable {α : Type*}

/-- Generalized regular expressions over the alphabet `α`: the regular expressions together with an
operator for the complement. -/
inductive GeneralizedRegularExpression (α : Type*) where
  /-- The empty language. -/
  | zero : GeneralizedRegularExpression α
  /-- The language that contains only the empty word. -/
  | epsilon : GeneralizedRegularExpression α
  /-- The language that contains only the one-letter word `a`. -/
  | char (a : α) : GeneralizedRegularExpression α
  /-- The union of two languages. -/
  | plus (P Q : GeneralizedRegularExpression α) : GeneralizedRegularExpression α
  /-- The concatenation of two languages. -/
  | comp (P Q : GeneralizedRegularExpression α) : GeneralizedRegularExpression α
  /-- The complement of a language in the set of all words over `α`. -/
  | compl (P : GeneralizedRegularExpression α) : GeneralizedRegularExpression α
  /-- The Kleene star of a language. -/
  | star (P : GeneralizedRegularExpression α) : GeneralizedRegularExpression α

namespace GeneralizedRegularExpression

/-- The language that a generalized regular expression describes. -/
def language : GeneralizedRegularExpression α → Language α
  | zero => 0
  | epsilon => 1
  | char a => {[a]}
  | plus P Q => P.language + Q.language
  | comp P Q => P.language * Q.language
  | compl P => P.languageᶜ
  | star P => P.language∗

/-- The star height of a generalized regular expression: the nesting depth of its Kleene stars. The
complement does not count. -/
def starHeight : GeneralizedRegularExpression α → ℕ
  | zero | epsilon | char _ => 0
  | plus P Q | comp P Q => max P.starHeight Q.starHeight
  | compl P => P.starHeight
  | star P => P.starHeight + 1

end GeneralizedRegularExpression

open GeneralizedRegularExpression

/-- `HasStarHeightAtMost L h` says that the language `L` has generalized star height at most `h`:
some generalized regular expression of star height at most `h` describes `L`. -/
def HasStarHeightAtMost (L : Language α) (h : ℕ) : Prop :=
  ∃ P : GeneralizedRegularExpression α, P.language = L ∧ P.starHeight ≤ h

/-- **The generalized star-height problem.** Does every regular language over a finite alphabet have
generalized star height at most $1$ [Sa09]? -/
@[category research open, question, AMS 68]
theorem generalized_star_height :
    ∀ (α : Type) [Finite α] (L : Language α), L.IsRegular → HasStarHeightAtMost L 1 := by
  sorry

/-- Every regular language over a finite alphabet has generalized star height at most $2$
[Pe26, Theorem 1.1]. This improves the bound $3$ of [OAI26, Theorem 1.1]. Both come with a Lean
proof. -/
@[category research solved, AMS 68]
theorem generalized_star_height.variants.at_most_two {α : Type*} [Finite α] (L : Language α)
    (hL : L.IsRegular) : HasStarHeightAtMost L 2 := by
  sorry

/-- Every language that is recognized by a finite nilpotent group has generalized star height at
most $1$ [Pe26, Corollary 14.2]. For groups of class at most $2$ this was proved in [PST92]. The
languages recognized by a group $G$ are the sets of words $w$ with $\varphi(w) \in S$, where
$\varphi : \alpha^* \to G$ is a morphism of monoids and $S \subseteq G$. -/
@[category research solved, AMS 20 68]
theorem generalized_star_height.variants.nilpotent {α G : Type*} [Finite α] [Group G] [Finite G]
    [Group.IsNilpotent G] (φ : α → G) (S : Set G) :
    HasStarHeightAtMost {w : List α | (w.map φ).prod ∈ S} 1 := by
  sorry

/-- A bound for the generalized star height can be increased. -/
@[category API, AMS 68]
theorem HasStarHeightAtMost.mono {L : Language α} {h k : ℕ} (hL : HasStarHeightAtMost L h)
    (hk : h ≤ k) : HasStarHeightAtMost L k :=
  hL.imp fun _ hP ↦ ⟨hP.1, hP.2.trans hk⟩

/-- The language of an ordinary regular expression has a finite generalized star height. -/
@[category API, AMS 68]
theorem exists_hasStarHeightAtMost (R : RegularExpression α) :
    ∃ h, HasStarHeightAtMost R.matches' h := by
  suffices ∃ P : GeneralizedRegularExpression α, P.language = R.matches' from
    this.elim fun P hP ↦ ⟨P.starHeight, P, hP, le_rfl⟩
  induction R with
  | zero => exact ⟨zero, rfl⟩
  | epsilon => exact ⟨epsilon, rfl⟩
  | char a => exact ⟨char a, rfl⟩
  | plus _ _ hP hQ =>
    obtain ⟨⟨P, hP⟩, Q, hQ⟩ := And.intro hP hQ
    exact ⟨plus P Q, congrArg₂ (· + ·) hP hQ⟩
  | comp _ _ hP hQ =>
    obtain ⟨⟨P, hP⟩, Q, hQ⟩ := And.intro hP hQ
    exact ⟨comp P Q, congrArg₂ (· * ·) hP hQ⟩
  | star _ hP =>
    obtain ⟨P, hP⟩ := hP
    exact ⟨star P, congrArg (·∗) hP⟩

/-- The language of all words has generalized star height $0$, because it is the complement of the
empty language. If the alphabet is not empty, an ordinary regular expression for it needs a Kleene
star. -/
@[category test, AMS 68]
theorem hasStarHeightAtMost_top : HasStarHeightAtMost (⊤ : Language α) 0 :=
  ⟨compl zero, compl_bot, le_rfl⟩

/-! ## An example: words of even length

The language $(aa)^*$ over the alphabet $\{a\}$ shows that generalized star height $0$ is not
enough for all regular languages. -/

/-- The words of even length over an alphabet with one letter. -/
def evenLength : Language Unit := {w | Even w.length}

/-- A word belongs to `evenLength` if and only if its length is even. -/
@[category API, AMS 68]
theorem mem_evenLength {w : List Unit} : w ∈ evenLength ↔ Even w.length := Iff.rfl

/-- A word over an alphabet with one letter is determined by its length. -/
@[category API, AMS 68]
theorem eq_replicate (w : List Unit) : w = List.replicate w.length () :=
  List.eq_replicate_length.2 fun _ _ ↦ rfl

/-- The words of even length form a regular language. -/
@[category test, AMS 68]
theorem isRegular_evenLength : evenLength.IsRegular := by
  let M : DFA Unit Bool := ⟨fun q _ ↦ !q, true, {true}⟩
  have hM (w : List Unit) : M.eval w = decide (Even w.length) := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w a ih =>
      rw [DFA.eval_append_singleton, ih, List.length_append, List.length_singleton]
      simp only [M, Nat.even_add_one, decide_not]
  refine ⟨Bool, inferInstance, M, ?_⟩
  ext w
  rw [DFA.mem_accepts, hM]
  simp [M, mem_evenLength]

/-- The words of even length form the language $(aa)^*$, so they have generalized star height at
most $1$. -/
@[category test, AMS 68]
theorem hasStarHeightAtMost_evenLength : HasStarHeightAtMost evenLength 1 := by
  refine ⟨star (comp (char ()) (char ())), ?_, le_rfl⟩
  ext w
  simp only [language, Language.mem_kstar, mem_evenLength]
  constructor
  · rintro ⟨S, rfl, hS⟩
    induction S with
    | nil => simp
    | cons y S ih =>
      obtain ⟨_, rfl, _, rfl, rfl⟩ := hS y (by simp)
      simpa [Nat.even_add] using ih fun z hz ↦ hS z (by simp [hz])
  · rintro ⟨k, hk⟩
    refine ⟨List.replicate k [(), ()], ?_, fun y hy ↦ ?_⟩
    · rw [eq_replicate w, eq_replicate (List.flatten _)]
      simp [hk, mul_two]
    · rw [List.eq_of_mem_replicate hy]
      exact ⟨[()], rfl, [()], rfl, rfl⟩

/-- A language of generalized star height $0$ over an alphabet with one letter contains all or none
of the words that are longer than some bound. -/
@[category API, AMS 68]
theorem exists_forall_replicate_mem {P : GeneralizedRegularExpression Unit}
    (hP : P.starHeight = 0) : ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      List.replicate m () ∈ P.language → List.replicate n () ∈ P.language := by
  induction P with
  | zero => exact ⟨0, fun _ _ _ _ h ↦ h.elim⟩
  | epsilon =>
    refine ⟨1, fun m hm n _ h ↦ ?_⟩
    have := congrArg List.length ((Language.mem_one _).1 h)
    simp only [List.length_replicate, List.length_nil] at this
    omega
  | char a =>
    refine ⟨2, fun m hm n _ h ↦ ?_⟩
    have := congrArg List.length (show List.replicate m () = [a] from h)
    simp only [List.length_replicate, List.length_singleton] at this
    omega
  | plus P Q ihP ihQ =>
    obtain ⟨hP, hQ⟩ := Nat.max_eq_zero_iff.1 hP
    obtain ⟨⟨N, hN⟩, K, hK⟩ := And.intro (ihP hP) (ihQ hQ)
    refine ⟨max N K, fun m hm n hn ↦ Or.imp (hN m ?_ n ?_) (hK m ?_ n ?_)⟩ <;> omega
  | comp P Q ihP ihQ =>
    obtain ⟨hP, hQ⟩ := Nat.max_eq_zero_iff.1 hP
    obtain ⟨⟨N, hN⟩, K, hK⟩ := And.intro (ihP hP) (ihQ hQ)
    refine ⟨N + K, fun m hm n hn ↦ ?_⟩
    rintro ⟨a, ha, b, hb, hab⟩
    rw [eq_replicate a] at ha
    rw [eq_replicate b] at hb
    have hlen : a.length + b.length = m := by simpa using congrArg List.length hab
    suffices ∃ i j, i + j = n ∧ List.replicate i () ∈ P.language ∧
        List.replicate j () ∈ Q.language by
      obtain ⟨i, j, rfl, hi, hj⟩ := this
      exact ⟨_, hi, _, hj, by simp⟩
    rcases le_or_gt N a.length with h | h <;> rcases le_or_gt K b.length with h' | h'
    · exact ⟨N, n - N, by omega, hN _ h _ le_rfl ha, hK _ h' _ (by omega) hb⟩
    · exact ⟨n - b.length, b.length, by omega, hN _ h _ (by omega) ha, hb⟩
    · exact ⟨a.length, n - a.length, by omega, ha, hK _ h' _ (by omega) hb⟩
    · omega
  | compl P ih =>
    obtain ⟨N, hN⟩ := ih hP
    exact ⟨N, fun m hm n hn h h' ↦ h (hN n hn m hm h')⟩
  | star P => exact absurd hP (Nat.succ_ne_zero _)

/-- The language $(aa)^*$ does not have generalized star height $0$. So the bound $1$ in
`generalized_star_height` cannot be replaced by $0$. -/
@[category test, AMS 68]
theorem not_hasStarHeightAtMost_evenLength : ¬ HasStarHeightAtMost evenLength 0 := by
  rintro ⟨P, hP, h0⟩
  obtain ⟨N, hN⟩ := exists_forall_replicate_mem (Nat.le_zero.1 h0)
  have h := hN (2 * N) (by omega) (2 * N + 1) (by omega)
  rw [hP] at h
  simp [mem_evenLength] at h

end GeneralizedStarHeight
