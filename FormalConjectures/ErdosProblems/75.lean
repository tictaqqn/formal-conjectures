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
# Erdős Problem 75

*References:*
* [erdosproblems.com/75](https://www.erdosproblems.com/75)
* [ALR14] Avart, C., Łuczak, T. and Rödl, V., *On generalized shift graphs*. Fund. Math. 226 (2014),
  173-199. [doi:10.4064/fm226-2-6](https://doi.org/10.4064/fm226-2-6)
* [Ch26] Chojecki, P., comment in the
  [discussion of the problem](https://www.erdosproblems.com/forum/thread/75) (April 2026).
* [OMA26] Lean proof of `erdos_75` (2026), [open-math-agents](
  https://github.com/lefttosolve2/open-math-agents/blob/d08d73fed99b27298b2008ccdb32336c5d813bd9/proofs/Erdos75.erdos_75.lean#L274)
-/

@[expose] public section

open Cardinal

namespace Erdos75

/--
Is there a graph of chromatic number `ℵ_ 1` with `ℵ_ 1` vertices such that for all
`ε > 0`, if `n` is sufficiently large and `H` is a subgraph on `n` vertices,
then `H` contains an independent set of size `> n ^ (1 - ε)`?

The answer is yes. The witness is the Specker graph. Its vertices are the increasing triples of
countable ordinals. The triples $a<b<c$ and $a'<b'<c'$ are adjacent when $a<b<a'<c<b'<c'$ or
$a'<b'<a<c'<b<c$. This graph has $\aleph_1$ vertices and chromatic number $\aleph_1$ [ALR14,
Theorem 2.3]. Each subgraph on $n\geq 2$ vertices has chromatic number $O(\log n)$ by [ALR14,
Lemma 3.8], so a largest colour class has at least $cn/\log n$ vertices for a constant $c>0$.
Chojecki noted this bound for the present problem [Ch26]. There is a Lean proof of this statement
[OMA26].
-/
@[category research solved, question, AMS 5]
theorem erdos_75 :
    ∃ (V : Type) (G : SimpleGraph V),
      G.chromaticCardinal = ℵ_ 1 ∧
      #V = ℵ_ 1 ∧
      ∀ ε > (0 : ℝ),
        ∀ᶠ (n : ℕ) in Filter.atTop, ∀ (H : G.Subgraph),
            H.verts.ncard = n →
            ∃ (I : Finset V),
              (I : Set V) ⊆ H.verts ∧
              G.IsIndepSet (I : Set V) ∧
              (I.card : ℝ) > (n : ℝ) ^ (1 - ε) := by
  sorry

end Erdos75
