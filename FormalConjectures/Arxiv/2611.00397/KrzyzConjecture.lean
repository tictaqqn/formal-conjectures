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
# Krzyż's conjecture

If $f$ is holomorphic on the unit disc, bounded in modulus by one, and has no zeros, then Krzyż's
conjecture says that every Taylor coefficient of positive order has modulus at most $2 / e$. The
bound is attained by $\exp(-(1 - z^n) / (1 + z^n))$. The paper by Xie treats the seventh
coefficient. Zhang [Zh26] proved the conjecture for every coefficient.

*References:*
- [arxiv/2611.00397](https://arxiv.org/abs/2611.00397)
  **Krzyż's conjecture for the seventh coefficient**
  by *Xiaohui Xie*
- [Zh26] T. Zhang, *A quantitative full degree theorem and a proof of the Krzyż conjecture*,
  [arXiv:2612.21364](https://arxiv.org/abs/2612.21364) (2026).
-/

@[expose] public section

namespace Arxiv.«2611.00397»

/-- **Krzyż's conjecture.** A zero-free holomorphic function on the unit disc bounded by one has
all Taylor coefficients of positive order bounded in modulus by $2 / e$.

Proved by Zhang [Zh26, Conjecture 1.1]. The paper reports a Lean 4 formalisation of the proof. -/
@[category research solved, AMS 30]
theorem krzyz_conjecture {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hbound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    ‖iteratedDeriv n f 0‖ / n.factorial ≤ 2 / Real.exp 1 := by
  sorry

end Arxiv.«2611.00397»
