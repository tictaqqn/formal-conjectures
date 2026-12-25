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
- [Ep26] Epoch AI, Lean proof of `erdos_101` by GPT-6.2 Astra (December 2026), [Spec.lean](
  https://github.com/epoch-research/LeanOpenProblems-results/blob/9f7bce5769f3c52be76f6c16f649bb44257c601e/runs/bloom68-gpt62astra-long-trajectory/b68p-seq-e101-0jjt5flxutgujf23/Erdos101.erdos_101/Submission/Spec.lean)
- [To26] Tokengrinder, *Erdős 588 on lines containing exactly $k$ points in the real plane* (2026).
  [Lean 4](https://github.com/tokengr1nder/Erdos588/tree/aebd8ab627eee5789942ed4939baf9f8d441126b)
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

This is true. GPT-6.2 Astra found a Lean proof of this statement [Ep26] in an Epoch AI evaluation
run on the benchmark of [AdBl26]. The linked Lean proof [To26] extends it to Erdős Problem 588.
This statement is the case $k = 4$ of that problem.
-/
@[category research solved, AMS 52, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000143"]
theorem erdos_101 : (fun n => (numLinesWithFourPointMax n : ℝ)) =o[atTop] (fun n => (n : ℝ)^2) := by
  sorry

-- TODO(firsching): formalize other results from the additional material

end Erdos101
