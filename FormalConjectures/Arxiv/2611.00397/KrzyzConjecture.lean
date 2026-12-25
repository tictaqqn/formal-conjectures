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
coefficient. In December 2026 Chan [Ch26], Mira [Mi26] and Zhang [Zh26] gave proofs for every
coefficient, each with a Lean formalisation.

*References:*
- [arxiv/2611.00397](https://arxiv.org/abs/2611.00397)
  **Krzyż's conjecture for the seventh coefficient**
  by *Xiaohui Xie*
- [Ch26] I. Chan, *A proof of the Krzyż conjecture's coefficient bound* (2026), with a [Lean proof](
  https://github.com/ianchan16384-ship-it/PalomarLeanKrzyz/blob/cd345941d63d4312d616b00408f2f27e4dca1641/Solution.lean#L16).
- [Mi26] Mira, *The Krzyż coefficient conjecture via an inverse phase*, preprint (2026),
  hexagon:2612.01694, with a [Lean proof](
  https://github.com/Mira-Cult/math/blob/e2caaf6526f91908b5004162b4100c88d655324d/notes/analysis/krzyz/lean/Krzyz/Conclusion.lean).
- [Zh26] T. Zhang, *A quantitative full degree theorem and a proof of the Krzyż conjecture*,
  [arXiv:2612.21364](https://arxiv.org/abs/2612.21364) (2026).
-/

@[expose] public section

namespace Arxiv.«2611.00397»

/-- **Krzyż's conjecture.** A zero-free holomorphic function on the unit disc bounded by one has
all Taylor coefficients of positive order bounded in modulus by $2 / e$.

This was proved by Chan [Ch26], Mira [Mi26] and Zhang [Zh26, Conjecture 1.1]. The first linked entry
is Chan's Lean proof and the second is Mira's. Chan's theorem `Krzyz.coefficient_bound` has the
hypotheses used here. -/
@[category research solved, AMS 30, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000019",
  formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000052"]
theorem krzyz_conjecture {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hbound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    ‖iteratedDeriv n f 0‖ / n.factorial ≤ 2 / Real.exp 1 := by
  sorry

end Arxiv.«2611.00397»
