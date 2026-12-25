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
# Conjecture 20.49

by A. Lucchini

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v50), Problem 20.49.

- [DL13] E. Detomi and A. Lucchini, *Probabilistic generation of finite groups with a unique
  minimal normal subgroup*, J. London Math. Soc. (2), 87, no. 3 (2013), 689–706.
- [Ab26] N. Abdul-Hadi, *A finite group of exponent 240 with no two-generated subgroup of exponent
  240*, preprint, [first version](
  https://github.com/nazeeh111/open-mathematics/blob/ae85707009542e1fb2e802e3329a3eb8aecd3134/problems/15-two-generator-exponent/paper.pdf)
  of 2 December 2026, with a [Lean proof](
  https://github.com/nazeeh111/open-mathematics/blob/50f690870613830425dc22e71207b808fe595250/problems/15-two-generator-exponent/lean/Acceptance.lean#L7)
  of 17 December 2026 for a second group of exponent 240.
- [Po26] The GitHub user porarrirr, [Lean proof with a group of exponent 120](
  https://github.com/porarrirr/lucchini-20-49/blob/677629dbb54a12da7ff73e2037f4cdd55b9723e1/Lucchini/Result.lean#L7),
  9 December 2026.
- [LL26] S. Li and H. Lv, *On subgroups of the same exponent in finite groups*, arXiv preprint
  (2026), [arXiv:2612.31947](https://arxiv.org/abs/2612.31947).
-/

@[expose] public section

namespace Kourovka.«20.49»

/--
Is it true that any finite group contains a $2$-generated subgroup with the same exponent?

No. Abdul-Hadi found a counterexample of exponent $240$ with OpenAI Codex [Ab26]. A counterexample
of exponent $120$ followed [Po26]. Li and Lv proved that $120$ is the least possible exponent of a
counterexample [LL26, Theorem B]. There are Lean proofs in [Ab26] and [Po26].
-/
@[category research solved, question, AMS 20]
theorem kourovka_20_49 :
    ¬ ∀ (G : Type) (_ : Group G), Finite G →
      ∃ a b : G, Monoid.exponent (Subgroup.closure {a, b}) = Monoid.exponent G := by
  sorry

/--
Any finite soluble group contains a $2$-generated subgroup with the same exponent.
The notebook records this case as known. It gives no reference for it.
-/
@[category research solved, AMS 20,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-14-000017",
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000291"]
theorem kourovka_20_49.variants.solvable :
    ∀ (G : Type) (_ : Group G), Finite G → Group.IsSolvable G →
      ∃ a b : G, Monoid.exponent (Subgroup.closure {a, b}) = Monoid.exponent G := by
  sorry

/--
Any finite group contains a $3$-generated subgroup with the same exponent [DL13].
-/
@[category research solved, AMS 20]
theorem kourovka_20_49.variants.three_generated :
    ∀ (G : Type) (_ : Group G), Finite G →
      ∃ a b c : G, Monoid.exponent (Subgroup.closure {a, b, c}) = Monoid.exponent G := by
  sorry

end Kourovka.«20.49»
