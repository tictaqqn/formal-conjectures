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
# Grundy's game

*Grundy's game* starts with one heap of objects. The two players take turns. A move splits one heap
into two nonempty heaps of different sizes. A player who cannot move loses.

By the Sprague–Grundy theorem, a heap of size $n$ is equivalent to a nim heap of some size $g(n)$,
the *nim-value* of $n$. Berlekamp, Conway and Guy conjectured that the sequence $g(n)$ is eventually
periodic. Flammenkamp computed the first $2^{35}$ values, but the question is open.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Grundy%27s_game)
- [BCG82] E. Berlekamp, J. H. Conway and R. Guy, *Winning Ways for your Mathematical Plays*,
  Academic Press (1982).
- [OEIS A002188](https://oeis.org/A002188)
-/

@[expose] public section

open Filter

namespace GrundysGame

/-- The nim-value $g(n)$ of a heap of size $n$ in Grundy's game. It is the least natural number
that is not of the form $g(a) \oplus g(b)$ with $a + b = n$ and $0 < a < b$, where $\oplus$ is the
bitwise exclusive or. -/
noncomputable def nimValue (n : ℕ) : ℕ :=
  sInf {v | ∀ a b, (ha : 0 < a) → (hab : a < b) → (h : a + b = n) →
    nimValue a ^^^ nimValue b ≠ v}
termination_by n
decreasing_by all_goals omega

/-- **The conjecture of Berlekamp, Conway and Guy.** The sequence of nim-values of Grundy's game is
eventually periodic [BCG82]. -/
@[category research open, AMS 5 91]
theorem grundys_game : ∃ p > 0, ∀ᶠ n in atTop, nimValue (n + p) = nimValue n := by
  sorry

/-- The set in the definition of `nimValue` is not empty, so its infimum is a minimum. -/
@[category API, AMS 91]
theorem isLeast_nimValue (n : ℕ) :
    IsLeast {v | ∀ a b, 0 < a → a < b → a + b = n → nimValue a ^^^ nimValue b ≠ v}
      (nimValue n) := by
  rw [nimValue]
  refine ⟨Nat.sInf_mem ?_, fun v hv ↦ Nat.sInf_le hv⟩
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset
    ((Finset.range n).image fun a ↦ nimValue a ^^^ nimValue (n - a))
  refine ⟨v, fun a b ha hab h hv' ↦ hv (Finset.mem_image.2 ⟨a, by simp; omega, ?_⟩)⟩
  rwa [show n - a = b by omega]

/-- The first nim-values, for heaps of size $0, 1, \dots, 20$. They agree with
[OEIS A002188](https://oeis.org/A002188). -/
@[category test, AMS 91]
theorem map_nimValue_range : (List.range 21).map nimValue =
    [0, 0, 0, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 3, 2, 1, 3, 2, 4, 3, 0] := by
  set l := [0, 0, 0, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 3, 2, 1, 3, 2, 4, 3, 0] with hl
  have key : ∀ n < 21, (∀ a < n, 0 < a → a < n - a → l.getD a 0 ^^^ l.getD (n - a) 0 ≠ l.getD n 0) ∧
      ∀ u < l.getD n 0, ∃ a < n, 0 < a ∧ a < n - a ∧ l.getD a 0 ^^^ l.getD (n - a) 0 = u := by
    decide
  have h (n : ℕ) (hn : n < 21) : nimValue n = l.getD n 0 := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      refine (isLeast_nimValue n).unique ⟨fun a b ha hab h ↦ ?_, fun v hv ↦ not_lt.1 fun hlt ↦ ?_⟩
      · obtain rfl : b = n - a := by omega
        rw [ih a (by omega) (by omega), ih (n - a) (by omega) (by omega)]
        exact (key n hn).1 a (by omega) ha hab
      · obtain ⟨a, han, ha, hab, h⟩ := (key n hn).2 v hlt
        refine hv a (n - a) ha hab (by omega) ?_
        rwa [ih a han (by omega), ih (n - a) (by omega) (by omega)]
  exact List.ext_getElem (by simp [hl]) fun n hn hn' ↦ by
    rw [List.getElem_map, List.getElem_range, h n (by simpa using hn), List.getD_eq_getElem _ _ hn']

end GrundysGame
