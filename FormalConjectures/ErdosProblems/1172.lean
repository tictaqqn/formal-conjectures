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
# Erdős Problem 1172

*References:*
- [erdosproblems.com/1172](https://www.erdosproblems.com/1172)
- [ErRa56] Erdős, P. and Rado, R., *A partition calculus in set theory*.
  Bull. Amer. Math. Soc. (1956), 427–489.
- [BHT93] Baumgartner, J. E., Hajnal, A. and Todorčević, S., *Extensions of the Erdős–Rado theorem*,
  in Finite and Infinite Combinatorics in Sets and Logic (1993), 1–17,
  [arXiv:math/9311207](https://arxiv.org/abs/math/9311207).
- [To26] Tokengrinder, [Lean proofs of parts 2 and 3](
  https://github.com/tokengr1nder/Erdos1172/blob/7f82f613ec0489ed3e73282f3bfe75edddb037aa/Erdos1172/Solution.lean)
  (2026).

This file states the three partition questions under GCH and one variant from [BHT93]. The fourth
question asks for consistency with GCH and is not included here.
-/

@[expose] public section

open Cardinal Ordinal

namespace Erdos1172

/--
**Erdős–Hajnal Problem 1172, Part 1.** Does GCH imply
$\omega_3 \to (\omega_2, \omega_1 + 2)^2$.

Yes. Under GCH the Erdős–Rado theorem [ErRa56] gives the stronger relation
$\omega_3 \to (\omega_2 + 1)^2_{\omega_1}$.

The list of open problems in [BHT93, p. 2] has Parts 2 and 3 but not this relation. The first
problem in that list is `erdos_1172.variants.countably_many_colors`.
-/
@[category research solved, question, AMS 5]
theorem erdos_1172.part1 :
    GCH → OrdinalRamsey (ω_ 3) (ω_ 2) (ω_ 1 + 2) := by
  sorry

/--
**Erdős–Hajnal Problem 1172, Part 2.** Does GCH imply
$\omega_3 \to (\omega_2 + \omega_1, \omega_2 + \omega)^2$.

Yes. Tokengrinder proved this in Lean in November 2026 [To26].
-/
@[category research solved, question, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-22-000002"]
theorem erdos_1172.part2 :
    GCH → OrdinalRamsey (ω_ 3) (ω_ 2 + ω_ 1) (ω_ 2 + ω) := by
  sorry

/--
**Erdős–Hajnal Problem 1172, Part 3.** Does GCH imply
$\omega_2 \to (\omega_1^{\omega+2} + 2, \omega_1 + 2)^2$.

Yes. Tokengrinder proved this in Lean in November 2026 [To26].
-/
@[category research solved, question, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-22-000002"]
theorem erdos_1172.part3 :
    GCH → OrdinalRamsey (ω_ 2) (ω_ 1 ^ (ω + 2) + 2) (ω_ 1 + 2) := by
  sorry

/--
Does GCH imply $\omega_3 \to (\omega_2 + 2)^2_\omega$? This relation says that every coloring of
the pairs from $\omega_3$ with countably many colors has a monochromatic set of order type
$\omega_2 + 2$.

Baumgartner, Hajnal and Todorčević [BHT93, p. 2] list this as an open problem together with
Parts 2 and 3. For finitely many colors, GCH implies $\omega_3 \to (\omega_2 + \xi)^2_k$ for every
countable ordinal $\xi$ [BHT93, Theorem 3.1].
-/
@[category research open, question, AMS 3 5]
theorem erdos_1172.variants.countably_many_colors :
    GCH → ∀ col : Sym2 (ω_ 3 : Ordinal.{0}).ToType → ℕ,
      ∃ (i : ℕ) (A : Set (ω_ 3 : Ordinal.{0}).ToType),
        (∀ x ∈ A, ∀ y ∈ A, x ≠ y → col s(x, y) = i) ∧ typeLT A = ω_ 2 + 2 := by
  sorry

/--
**Erdős–Rado theorem** [ErRa56] specialized under GCH:
$\omega_2 \to (\omega_1 + 1, \omega_1 + 1)^2$. Under GCH, $(2^{\aleph_0})^+ = \aleph_2$,
so the Erdős–Rado theorem at $\kappa = \aleph_0$ gives a monochromatic clique of order
type $\omega_1 + 1$ in any 2-coloring of $K_{\omega_2}$. Parts 2 and 3 of Problem 1172
ask for strictly larger homogeneous sets than the Erdős–Rado theorem gives.
-/
@[category research solved, AMS 5]
theorem erdos_rado_binary_instance (hGCH : GCH) :
    OrdinalRamsey (ω_ 2) (ω_ 1 + 1) (ω_ 1 + 1) := by
  sorry

end Erdos1172
