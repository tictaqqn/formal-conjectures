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
# Half-Fibonacci sequence

$a(0) = 1, a(1) = 3$; for $n \ge 2$, $a(n) = f(a(n-1)) + f(a(n-2))$ where $f(x) = x/2$ if $x$
is even
and $f(x) = x$ if $x$ is odd.

*References:*
- [A120424](https://oeis.org/A120424)
- [Ad26] Adamczewski, T., *OEIS Open: How many conjectures can language models turn into theorems?*
  (2026). [arXiv:2608.11941](https://arxiv.org/abs/2608.11941)
- [Ep26] Epoch AI, Lean proof that the two conjectures cannot both hold (2026), [Spec.lean](
  https://github.com/epoch-research/LeanOpenProblems-results/blob/92d87bf2d98fbdde7027ff6ad7e0bdaddcd1a4fb/runs/oeis-full-50usd-ant-j0j0g4uzligm1k41/oeis_a120424_conjecture_0/Submission/Spec.lean)
-/

@[expose] public section

namespace OeisA120424

/-- Halve even numbers, leave odd numbers unchanged. -/
def f (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else x

/-- Half-Fibonacci sequence starting with $1, 3$. -/
def a : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | n + 2 => f (a (n + 1)) + f (a n)

/-- Value of the sequence `a` at 0. -/
@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by rfl

/-- Value of the sequence `a` at 1. -/
@[category test, AMS 11]
theorem a_1 : a 1 = 3 := by rfl

/-- Value of the sequence `a` at 2. -/
@[category test, AMS 11]
theorem a_2 : a 2 = 4 := by rfl

/-- Value of the sequence `a` at 3. -/
@[category test, AMS 11]
theorem a_3 : a 3 = 5 := by rfl

/-- Value of the sequence `a` at 4. -/
@[category test, AMS 11]
theorem a_4 : a 4 = 7 := by rfl

/--
Conjecture (1): The natural density of even terms in the sequence is $1/2$.-/
@[category research open, AMS 11]
theorem conjecture1 :
    Filter.Tendsto (fun n : ℕ => ((Finset.filter (fun k => a k % 2 = 0) (Finset.range n)).card
        : ℝ) / (n : ℝ))
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
  sorry

/--
Conjecture (2): There are infinitely many consecutive pairs that differ by 1.-/
@[category research open, AMS 11]
theorem conjecture2 :
    Set.Infinite {n : ℕ | a (n + 1) = a n + 1 ∨ a n = a (n + 1) + 1} := by
  sorry

/--
The two conjectures cannot both hold. If the even terms have natural density $1/2$, then only
finitely many consecutive pairs differ by $1$. This was proved in Lean [Ep26] by a language model in
the evaluation of [Ad26].
-/
@[category research solved, AMS 11]
theorem not_conjecture1_and_conjecture2 : ¬ (type_of% conjecture1 ∧ type_of% conjecture2) := by
  sorry

end OeisA120424
