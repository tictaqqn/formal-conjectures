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
# Erdős Problem 101

*References:*
- [erdosproblems.com/101](https://www.erdosproblems.com/101)
- [AdBl26] Adamczewski, T. and Bloom, T., *FrontierMath Erdős* (2026).
  [arXiv:2609.25050](https://arxiv.org/abs/2609.25050)
- [Ep26] Epoch AI, Lean proof of `erdos_101` in the
  *FrontierMath Erdős* evaluation (2026), [Spec.lean](
  https://github.com/epoch-research/LeanOpenProblems-results/blob/92d87bf2d98fbdde7027ff6ad7e0bdaddcd1a4fb/runs/erdos-gpt-6.3-astra_max-01a269b4-94cd-723a-b0c3-a95c32da48f7/Erdos101.erdos_101/Submission/Spec.lean)
-/

@[expose] public section



namespace Erdos101

open EuclideanGeometry Filter Asymptotics

/--
The maximum number of lines containing exactly $4$ points among all sets $S$ of $n$
points in $\mathbb{R}^2$ satisfying the condition that no five points are collinear.
-/
noncomputable def numLinesWithFourPointMax (n : ℕ) : ℕ :=
  sSup {((linesWithPointsFor 4 S).ncard)| (S : Set ℝ²)
    (_ : S.ncard = n) (_ : S.Finite) (_ : NonCollinearFor 5 S)}

/--
Given $n$ points in $\mathbb{R}^2$, no five of which are on a line, the number of
lines containing four points is $o(n^2)$.

This is true. Epoch AI published a Lean proof of this statement [Ep26], found by a language model on
the benchmark of [AdBl26].
-/
@[category research solved, AMS 52]
theorem erdos_101 : (fun n => (numLinesWithFourPointMax n : ℝ)) =o[atTop] (fun n => (n : ℝ)^2) := by
  sorry

-- TODO(firsching): formalize other results from the additional material

end Erdos101
