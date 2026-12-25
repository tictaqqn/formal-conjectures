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
# Erdős Problem 773

*References:*
- [erdosproblems.com/773](https://www.erdosproblems.com/773)
- [AdBl26] Adamczewski, T. and Bloom, T., *FrontierMath Erdős* (2026).
  [arXiv:2609.25050](https://arxiv.org/abs/2609.25050)
- [AlEr85] Alon, Noga and Erdős, P., *An application of graph theory to additive number theory*.
  European J. Combin. (1985), 201-203.
- [Ep26] Epoch AI, Lean disproof of `erdos_773` by a swarm of GPT-6.2 Astra agents (December 2026),
  [Spec.lean](
  https://github.com/epoch-research/LeanOpenProblems-results/blob/9f7bce5769f3c52be76f6c16f649bb44257c601e/runs/bloom68-gpt62astra-swarm32/b68p-sw32-e773-dgb2leobswitzpr2/Erdos773.erdos_773/Submission/prover-25/Spec.lean)
- [Er80] Erdős, Paul, *A survey of problems in combinatorial number theory*. Ann. Discrete Math.
  (1980), 89-115.
- [Ho26] Holland, Tyler, *A fixed power saving for Sidon subsets of the squares* (2026), with a
  [Lean proof](https://github.com/GitDrippin/Erdos773/blob/9ca06873b55cbc6eb4434f2ba02bf95be0a451ea/Unconditional773/Main.lean#L13)
- [LeTh95] Lefmann, Hanno and Thiele, Torsten, *Point sets with distinct distances*. Combinatorica
  (1995), 379--408.
-/

@[expose] public section

namespace Erdos773

open Filter

/--
What is the size of the largest Sidon subset $A\subseteq\{1,2^2,\ldots,N^2\}$? Is it $N^{1-o(1)}$?

The answer to the second question is no. GPT-6.2 Astra agents found a Lean disproof [Ep26] in an
Epoch AI evaluation run on the benchmark of [AdBl26]. The AI-assisted project of Holland [Ho26]
proves in the linked formal proof that the size is less than $N^{1-10^{-120}}$ for all large $N$.
The exact order of growth remains open.
-/
@[category research solved, question, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000029"]
theorem erdos_773 :
    ¬ ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ (1 - ε) ≤
        (Finset.maxSidonSubsetCard
          (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) : ℝ) := by
  sorry

end Erdos773
