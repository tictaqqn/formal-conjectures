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
# Green's Open Problem 53

*References:*
- [Gr24] [Green's Open Problems](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.53)
- [Di26] The GitHub user bdilouya, Lean disproof of `green_53` (2026), [open-math-agents](
  https://github.com/lefttosolve2/open-math-agents/blob/d08d73fed99b27298b2008ccdb32336c5d813bd9/proofs/Green53.green_53.lean#L1175)

-/

@[expose] public section

open Filter Function Real
open scoped Pointwise

namespace Green53

/--
Suppose that $\mathbb{F}_2^n$ is partitioned in to sets $A_1, ..., A_K$.
Does $2A_i$ contain a coset of codimension $O_K(1)$ for some $i$?

The answer is no. There is a Lean disproof [Di26]: for every $d$ there are $n$ and a partition of
$\mathbb{F}_2^n$ into $258$ sets such that no $2A_i$ contains a coset of codimension at most $d$.
This does not settle the case $K = 3$, which [Gr24] mentions separately.
-/
@[category research solved, question, AMS 5 11]
theorem green_53 :
    ¬ ∃ (c : ℕ → ℕ), ∀ (n K : ℕ) (A : Fin K → Set (𝔽₂ n)),
      (⋃ i, A i) = Set.univ →
      Pairwise (Disjoint on A) →
      ∃ (i : Fin K) (S : AffineSubspace (ZMod 2) (𝔽₂ n)),
        (S : Set (𝔽₂ n)) ⊆ A i + A i ∧
        n ≤ Module.finrank (ZMod 2) S.direction + c K := by
  sorry

-- TODO(jgd): Implement variants from Green's comments [Gr24].

end Green53
