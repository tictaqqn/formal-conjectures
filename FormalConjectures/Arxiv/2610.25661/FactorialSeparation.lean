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
# The factorial separation conjecture

The paper proves the conjecture in several cases: when the exponent $k$ is divisible by $3$ (it
then holds for $n \ge 6$), for even $k \ge 4$, when every prime factor of $m$ is at most $n + 2$,
and for exponents divisible by $5$ in the range $8 \le n \le 1100$ and for all sufficiently
large $n$.

*References:*
- [arxiv/2610.25661](https://arxiv.org/abs/2610.25661)
  **The factorial separation conjecture**
  by *Valmir Krasniqi*
- [Be26] A. Berish, *A Lean 4 proof of the Brocard–Ramanujan problem (Erdős 398)* (2026),
  [doi:10.5281/zenodo.25234335](https://doi.org/10.5281/zenodo.25234335)
- [Ho26] K. Z.-U. Hotta, *The Brocard–Ramanujan Equation and the Separation of Factorials from
  Perfect Powers* (2026), [Hexagon 2612.02559](https://hexagonmath.org/2612.02559v1)
- [Te26] C. T. Terrapin, *Factorial separation from perfect powers in Lean 4* (2026),
  [Solution.lean](
  https://github.com/CTTerrapin/factorial-separation/blob/194e02b9db758dde2275cef58c2c867ed8660943/Solution.lean#L17)
-/

@[expose] public section

namespace Arxiv.«2610.25661»

/--
**Factorial Separation Conjecture** (Conjecture 1.1): for every $n \ge 8$ and all integers
$m, k \ge 2$, the factorial $n!$ and the perfect power $m^k$ differ by more than $n$:
$$|n! - m^k| > n.$$

This is true. Hotta posted a proof on 15 December 2026 [Ho26, Theorem 1.2]. Terrapin published a
Lean proof one day later [Te26]. The Lean proof adapts parts of the Lean proof of Berish for
$n! + 1 = m^2$ [Be26].
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000203"]
theorem factorial_separation (n m k : ℕ) (hn : 8 ≤ n) (hm : 2 ≤ m) (hk : 2 ≤ k) :
    (n : ℤ) < |(n.factorial : ℤ) - (m : ℤ) ^ k| := by
  sorry

end Arxiv.«2610.25661»
