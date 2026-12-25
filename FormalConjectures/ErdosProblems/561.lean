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
# Erdős Problem 561

*References:*
- [erdosproblems.com/561](https://www.erdosproblems.com/561)
- [BEFRS78] Burr, S. A. and Erdős, P. and Faudree, R. J. and Rousseau, C. C. and Schelp, R. H.,
  Ramsey-minimal graphs for multiple copies. Nederl. Akad. Wetensch. Indag. Math. (1978), 187-195.
- [Ch26] Y. Chen, *Formalized Results on Written on the Wall II, Erdős Problems 561 and 719,
  Tree Hitting-Time Asymmetry, and OEIS A217785 in Lean 4*,
  [yingchen066/lhd-extremal-graphs-lean](https://github.com/yingchen066/lhd-extremal-graphs-lean)
  (2026), registered as
  [PALOMAR-2026-12-04-000016](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000016).
- [Le26] Leshner, R., *Erdős Problem 561: Size Ramsey Numbers of Star Forests* (2026),
  [rleshner/erdos-561](
  https://github.com/rleshner/erdos-561/blob/e295aeb88d59b15a0eeb2036712ea7d074a001fc/Erdos561.lean#L104)
- [Li26] Liu, P., *Size Ramsey numbers of arbitrary star forests* (2026).
  [doi:10.5281/zenodo.23879458](https://doi.org/10.5281/zenodo.23879458)
- [Sh26] shuaoo-create, Lean proof of Theorem 1.1 of [Li26] (2026), [jsp-000452-lean](
  https://github.com/shuaoo-create/jsp-000452-lean/blob/811107919a52ba9bbc6f06b3984209d4d31d5eac/Proof/JSP452OfficialProof.lean#L29)
- [Wi26] Wijaya, R. M. (deetilya), Lean proof of `erdos_561` (2026), [open-math-agents](
  https://github.com/lefttosolve2/open-math-agents/blob/d08d73fed99b27298b2008ccdb32336c5d813bd9/proofs/Erdos561.erdos_561.lean#L8155)
-/

@[expose] public section

namespace Erdos561

open SimpleGraph

/-- `F(s,n)` is the disjoint union of the stars $K_{1,n_i}$. The vertex $(i,0)$ is the center
of component $i$; its other $n_i$ vertices are leaves. -/
local notation "F(" s ", " n ")" =>
  fromRel (fun (u v : Σ i : Fin s, Fin (n i + 1)) ↦
    Sigma.fst u = Sigma.fst v ∧
      (Fin.val (Sigma.snd u) = 0 ∨ Fin.val (Sigma.snd v) = 0))

/--
Let $\hat{R}(G)$ denote the size Ramsey number, the minimal number of edges $m$ such that there
is a graph $H$ with $m$ edges such that in any $2$-colouring of the edges of $H$ there is a
monochromatic copy of $G$.

Let $F_1$ and $F_2$ be the union of stars. More precisely, let
$F_1=\cup_{i\leq s}K_{1,n_i}$ and $F_2=\cup_{j\leq t}K_{1,m_j}$ with
$n_1\geq\cdots\geq n_s\geq1$ and $m_1\geq\cdots\geq m_t\geq1$. Prove that
$$\hat{R}(F_1,F_2)=\sum_{2\leq k\leq s+t}l_k$$
where
$$l_k=\max\{n_i+m_j-1:i+j=k\}.$$

The unions are vertex-disjoint, and $s,t\geq1$. Lean indices start at zero, so the condition
$i+j=k$ is represented by $(i+1)+(j+1)=k$.

This is true. It was proved by Liu [Li26, Theorem 1.1]. Liu's theorem was first formalized in Lean
in [Sh26]. Leshner [Le26] and Wijaya [Wi26] later published other Lean proofs.
-/
@[category research solved, AMS 5]
theorem erdos_561 :
    ∀ (s t : ℕ), 1 ≤ s → 1 ≤ t →
    ∀ (n : Fin s → ℕ) (m : Fin t → ℕ),
      Antitone n → Antitone m → (∀ i, 1 ≤ n i) → (∀ j, 1 ≤ m j) →
      sizeRamsey F(s, n) F(t, m) =
        ∑ k ∈ Finset.Icc 2 (s + t),
          ((Finset.univ : Finset (Fin s × Fin t)).filter
            (fun p ↦ (p.1.val + 1) + (p.2.val + 1) = k)).sup
              (fun p ↦ n p.1 + m p.2 - 1) := by
  sorry

/--
Universal constructive upper bound for the two-colour size Ramsey number of arbitrary pairs of
star forests: taking the host star forest $H = \bigsqcup_{k=2}^{s+t} K_{1, l_k}$ with
$l_k = \max_{(i+1)+(j+1)=k}(n_i + m_j - 1)$ forces either $F_1 \sqsubseteq R$ or
$F_2 \sqsubseteq H \setminus R$ in every $2$-edge-colouring [BEFRS78, Ch26].
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000016&version=1"]
theorem erdos_561.variants.upper :
    ∀ (s t : ℕ), 1 ≤ s → 1 ≤ t →
    ∀ (n : Fin s → ℕ) (m : Fin t → ℕ),
      Antitone n → Antitone m → (∀ i, 1 ≤ n i) → (∀ j, 1 ≤ m j) →
      sizeRamsey F(s, n) F(t, m) ≤
        ∑ k ∈ Finset.Icc 2 (s + t),
          ((Finset.univ : Finset (Fin s × Fin t)).filter
            (fun p ↦ (p.1.val + 1) + (p.2.val + 1) = k)).sup
              (fun p ↦ n p.1 + m p.2 - 1) := by
  sorry

end Erdos561
