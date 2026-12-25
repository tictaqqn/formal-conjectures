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
# Erdős Problem 352

*References:*
- [erdosproblems.com/352](https://www.erdosproblems.com/352)
- [Ch26] Chen, Y. (yxchen-leo), Lean proof of `erdos_352` with $c = 74$ (2026), [open-math-agents](
  https://github.com/lefttosolve2/open-math-agents/blob/d08d73fed99b27298b2008ccdb32336c5d813bd9/proofs/Erdos352.erdos_352.lean#L3448)
- [Qi26] Qin, Z., *Erdős Problem #352 in Lean 4* (2026), [humanfia/math](
  https://github.com/humanfia/math/blob/5b62a82fd77d6819c0736aaa437f771603e1b040/erdos/erdos_352/Erdos352/Geometry/Euclidean/Triangle/PrescribedArea.lean#L110)
-/

@[expose] public section

open scoped EuclideanGeometry
open scoped ProbabilityTheory

namespace Erdos352

/--
Is there some $c > 0$ such that every measurable $A \subseteq \mathbb{R}^2$ of measure $\geq c$
 contains the vertices of a triangle of area 1?

The answer is yes. There is a Lean proof [Qi26], which gives no explicit value of $c$. Chen later
gave a Lean proof with $c = 74$ [Ch26].
-/
@[category research solved, question, AMS 51]
theorem erdos_352 :
    ∃ c > (0: ℝ), ∀ A : Set ℝ², MeasurableSet A → ℙ A ≥ c.toEReal
       → (∃ t : Affine.Triangle ℝ ℝ²,
           (∀ p : Fin 3, t.points p ∈ A) ∧
           EuclideanGeometry.triangle_area (t.points 0) (t.points 1) (t.points 2) = 1) := by
  sorry

end Erdos352
