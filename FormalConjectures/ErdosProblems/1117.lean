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
# Erdős Problem 1117

*References:*
- [erdosproblems.com/1117](https://www.erdosproblems.com/1117)
- [GlPa24] Glücksam, Adi and Pardo-Simón, Leticia, An approximate solution to Erdős' maximum modulus
  points problem. J. Math. Anal. Appl. (2024), Paper No. 127768, 20.
- [Ha74] Hayman, W. K., Research problems in function theory: new problems. (1974), 155--180.
- [HePi68] Herzog, F. and Piranian, G., The counting function for points of maximum modulus. (1968),
  240--243.
- [Li26] Li, Yunpeng, [A cofinal bound for maximum-modulus points of entire
  functions](https://github.com/liyunpeng1991/liyunpeng1991.github.io/blob/6190c7574d2c127bbf4214c8310adf5df9e6d676/papers/maximum-modulus-points-v2.pdf).
  Preprint, version 2 (2026).
-/

@[expose] public section

open Filter

namespace Erdos1117

/--
Let $f(z)$ be an entire function which is not a monomial. Let $\nu(r)$ count the number of $z$ with
$\lvert z\rvert=r$ such that $\lvert f(z)\rvert=\max_{\lvert z\rvert=r}\lvert f(z)\rvert$. (This is
a finite quantity if $f$ is not a monomial.)

Is it possible for$$\limsup \nu(r)=\infty?$$

This is Problem 2.16 in [Ha74], where it is attributed to Erdős.
The answer to the first question is yes, as shown by Herzog and Piranian [HePi68].
-/
@[category research solved, question, AMS 30]
theorem erdos_1117.part.a :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
    (¬ ∃ (c : ℂ) (n : ℕ), ∀ z, f z = c * z ^ n) ∧
    ∀ N : ℕ, ∃ᶠ r : ℝ in atTop,
      {z | ‖z‖ = r ∧ ‖f z‖ = sSup ((norm ∘ f) '' Metric.sphere 0 r)}.ncard ≥ N := by
  sorry

/--
Is it possible for$$\liminf \nu(r)=\infty?$$

The answer is no. For every entire $f$ that is not a monomial there are a constant $B$ and
arbitrarily large $r$ with $\nu(r) \leq B$ [Li26, Theorem 1]. Yao Xu formalised the proof in Lean.
An 'approximate' affirmative answer is given by Glücksam and Pardo-Simón [GlPa24].
-/
@[category research solved, question, AMS 30, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-06-000007&version=1"]
theorem erdos_1117.part.b :
    ¬ ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
    (¬ ∃ (c : ℂ) (n : ℕ), ∀ z, f z = c * z ^ n) ∧
    Tendsto (fun r : ℝ ↦ {z | ‖z‖ = r ∧ ‖f z‖ = sSup ((norm ∘ f) '' Metric.sphere 0 r)}.ncard)
      atTop atTop := by
  sorry

end Erdos1117
