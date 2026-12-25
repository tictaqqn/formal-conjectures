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
# Erdős Problem 713

*References:*
- [erdosproblems.com/713](https://www.erdosproblems.com/713)
- [AdBl26] Adamczewski, T. and Bloom, T., *FrontierMath Erdős* (2026).
  [arXiv:2609.25050](https://arxiv.org/abs/2609.25050)
- [Ep26] Epoch AI, Lean disproof of `erdos_713.parts.i` by GPT-6.2 Astra (December 2026),
  [Spec.lean](
  https://github.com/epoch-research/LeanOpenProblems-results/blob/9f7bce5769f3c52be76f6c16f649bb44257c601e/runs/bloom68-gpt62astra-attempts/b68p-ep-15-0vcsy2xiawohuzth/Erdos713.erdos_713.parts.i/Submission/Spec.lean)
- [Er67d] Erdős, P., *Some recent results on extremal problems in graph theory. {R}esults*. (1967),
  117--123 (English); pp. 124--130 (French).
- [ErSi70] Erdős, P. and Simonovits, M., *Some extremal problems in graph theory*. Combinatorial
  theory and its applications, I-III (Proc. Colloq., Balatonfüred, 1969) (1970), 377-390.
- [FrFu87] Frankl, P. and Füredi, Z., *Exact solution of some Turán-type problems*. J. Combin.
  Theory Ser. A (1987), 226--262.
- [FuGe21] Füredi, Zoltán and Gerbner, Dániel, *Hypergraphs without exponents*. J. Combin. Theory
  Ser. A (2021), Paper No. 105517, 9.
- [Js26] jsk1004ha, Lean disproof of `erdos_713.parts.i` (2026), [open-math-agents](
  https://github.com/lefttosolve2/open-math-agents/blob/d08d73fed99b27298b2008ccdb32336c5d813bd9/proofs/Erdos713.erdos_713.parts.i.lean#L8896)
- [KWZ26] Kang, L., Wang, Y. and Zhao, X., *Bipartite Turán numbers without asymptotic leading
  coefficients* (2026). [arXiv:2612.24129](https://arxiv.org/abs/2612.24129)
- [WaZh26] Wang, Y. and Zhao, X., *A Turán number with no asymptotic leading coefficient* (2026).
  [Hexagon 2612.00389v1](https://hexagonmath.org/2612.00389v1)
-/

@[expose] public section

open Filter SimpleGraph

namespace Erdos713

open scoped Classical in
/--
Is it true that, for every bipartite graph $G$, there exists some $\alpha\in [1,2)$ and $c>0$ such that $$\mathrm{ex}(n;G)\sim cn^\alpha?$$

The condition that $G$ have at least two edges excludes degenerate forbidden graphs whose
extremal number is eventually zero, for which the displayed asymptotic with $c>0$ is impossible.

The answer is no. GPT-6.2 Astra found a Lean disproof [Ep26] in an Epoch AI evaluation run on the
benchmark of [AdBl26]. A second Lean disproof [Js26] adapts a construction of Wang and Zhao
[WaZh26], who had disproved the version for finite families of graphs. Kang, Wang and Zhao [KWZ26]
give a written proof. They construct infinitely many bipartite graphs $G$ such that
$\mathrm{ex}(n;G)$ has order $n^{3/2}$ and $\mathrm{ex}(n;G)/n^{3/2}$ does not converge.
-/
@[category research solved, question, AMS 5]
theorem erdos_713.parts.i :
    ¬ ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
      ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
        Asymptotics.IsEquivalent atTop
          (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => c * (n : ℝ) ^ α) := by
  sorry

open scoped Classical in
/--
Must $\alpha$ be rational?

The same nondegeneracy condition on $G$ is used as in part (i). Rationality means that the real
number $\alpha$ lies in the image of the canonical embedding $\mathbb{Q}\to\mathbb{R}$.
-/
@[category research open, question, AMS 5]
theorem erdos_713.parts.ii :
    ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
      ∀ α c : ℝ, α ∈ Set.Ico 1 2 → 0 < c →
        Asymptotics.IsEquivalent atTop
          (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => c * (n : ℝ) ^ α) →
        α ∈ Set.range ((↑) : ℚ → ℝ) := by
  sorry

end Erdos713
