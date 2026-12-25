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
# Pointwise convergence of multiple ergodic averages

*Reference:* [arxiv/1103.3808](https://arxiv.org/abs/1103.3808)
**Some open problems on multiple ergodic averages**
by *Nikos Frantzikinakis*, Section 5.1.3, Problem 11.

In the survey a system $(X, \mathcal{X}, \mu, T)$ is a probability space with an invertible
measure preserving transformation $T$. No ergodicity is assumed.

- [Bo90] J. Bourgain, *Double recurrence and almost sure convergence*, J. Reine Angew. Math. 404
  (1990), 140–161.
- [KMT22] B. Krause, M. Mirek and T. Tao, *Pointwise ergodic theorems for non-conventional
  bilinear polynomial averages*, Ann. of Math. (2) 195 (2022), 997–1109.
  [arXiv:2008.00857](https://arxiv.org/abs/2008.00857)
- [OAI26] OpenAI, *Pointwise convergence of fourfold ergodic averages for mixing transformations*,
  [OpenAI Math Release preprint](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Pointwise-convergence-of-fourfold-ergodic-averages-for-mixing-transformations-October-4-2026)
  (2026).
- [GHWXZ26] Z. Guo, Z. Hu, R. Wan, R. Xiao and S. Zhang, *Pointwise convergence of linear multiple
  ergodic averages for one transformation*, manuscript (2026), with [Lean code](
  https://github.com/shuhaozhangyichen/linear-pointwise-averages-lean/tree/02a3e9484e3b6aa7252db37adad2b69ec0b68603).
-/

@[expose] public section

open scoped Topology
open Filter MeasureTheory

namespace Arxiv.«1103.3808»

/--
**Problem 11, first average.** Let $(X, \mathcal{X}, \mu, T)$ be a system and
$f, g, h \in L^\infty(\mu)$ be functions. Show that the averages
$$\frac{1}{N} \sum_{n=1}^{N} f(T^n x) \cdot g(T^{2n} x) \cdot h(T^{3n} x)$$
converge pointwise almost everywhere.

A preprint of October 2026 [OAI26, Lemma 2.1] claims a proof for every invertible system on a
standard probability space. A manuscript of December 2026 [GHWXZ26] claims a proof for every system,
as a case of `problem_11.variants.linear`. Neither is refereed, and the Lean code of the manuscript
assumes $11$ results from the literature as axioms, so this statement stays `research open`.
-/
@[category research open, AMS 28 37]
theorem problem_11.parts.i {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    (f g h : X → ℂ) (hf : MemLp f ⊤ μ) (hg : MemLp g ⊤ μ) (hh : MemLp h ⊤ μ) :
    ∀ᵐ x ∂μ, ∃ L : ℂ, Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ *
      ∑ n ∈ Finset.Icc 1 N, f ((⇑T)^[n] x) * g ((⇑T)^[2 * n] x) * h ((⇑T)^[3 * n] x))
      atTop (𝓝 L) := by
  sorry

/--
**Problem 11, second average.** Let $(X, \mathcal{X}, \mu, T)$ be a system and
$f, g \in L^\infty(\mu)$ be functions. Show that the averages
$$\frac{1}{N} \sum_{n=1}^{N} f(T^n x) \cdot g(T^{n^2} x)$$
converge pointwise almost everywhere.

This was proved by Krause, Mirek and Tao [KMT22, Theorem 1.17 (ii)]. Their theorem covers every
polynomial $P \in \mathbb{Z}[n]$ of degree at least $2$ in place of $n^2$.
-/
@[category research solved, AMS 28 37]
theorem problem_11.parts.ii {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    (f g : X → ℂ) (hf : MemLp f ⊤ μ) (hg : MemLp g ⊤ μ) :
    ∀ᵐ x ∂μ, ∃ L : ℂ, Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ *
      ∑ n ∈ Finset.Icc 1 N, f ((⇑T)^[n] x) * g ((⇑T)^[n ^ 2] x)) atTop (𝓝 L) := by
  sorry

/--
The linear case with any number of functions: for a system $(X, \mathcal{X}, \mu, T)$, functions
$f_1, \dots, f_d \in L^\infty(\mu)$ and integers $a_1, \dots, a_d$, the averages
$$\frac{1}{N} \sum_{n=1}^{N} \prod_{j=1}^{d} f_j(T^{a_j n} x)$$
converge pointwise almost everywhere.

The first average of Problem 11 is the case $d = 3$, $(a_1, a_2, a_3) = (1, 2, 3)$. At the time
of the survey, pointwise convergence was known only for one function and for two functions with
linear exponents. This statement is also a special case of the
Furstenberg–Bergelson–Leibman conjecture, as stated in the introduction of [KMT22].

The manuscript [GHWXZ26] claims a proof. It is not refereed, and its Lean code assumes $11$ results
from the literature as axioms, so this statement stays `research open`.
-/
@[category research open, AMS 28 37]
theorem problem_11.variants.linear {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    (d : ℕ) (a : Fin d → ℤ) (f : Fin d → X → ℂ) (hf : ∀ j, MemLp (f j) ⊤ μ) :
    ∀ᵐ x ∂μ, ∃ L : ℂ, Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ *
      ∑ n ∈ Finset.Icc 1 N, ∏ j, f j (((T.toEquiv : Equiv.Perm X) ^ (a j * (n : ℤ))) x))
      atTop (𝓝 L) := by
  sorry

/--
Two functions with linear exponents: for a system $(X, \mathcal{X}, \mu, T)$, functions
$f, g \in L^\infty(\mu)$ and distinct nonzero integers $a, b$, the averages
$$\frac{1}{N} \sum_{n=1}^{N} f(T^{a n} x) \cdot g(T^{b n} x)$$
converge pointwise almost everywhere.

This is Bourgain's double recurrence theorem [Bo90], in the form of [KMT22, Theorem 1.16]. The
linked Lean proof is of a more general theorem on two commuting transformations. It gives this
statement for the transformations $T^a$ and $T^b$.
-/
@[category research solved, AMS 28 37, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-18-000026"]
theorem problem_11.variants.double_recurrence {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (f g : X → ℂ) (hf : MemLp f ⊤ μ) (hg : MemLp g ⊤ μ) :
    ∀ᵐ x ∂μ, ∃ L : ℂ, Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ *
      ∑ n ∈ Finset.Icc 1 N, f (((T.toEquiv : Equiv.Perm X) ^ (a * (n : ℤ))) x) *
        g (((T.toEquiv : Equiv.Perm X) ^ (b * (n : ℤ))) x)) atTop (𝓝 L) := by
  sorry

end Arxiv.«1103.3808»
