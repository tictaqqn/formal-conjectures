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
# Langton's Ant

**Langton's ant** is a two-dimensional universal Turing machine on the square lattice $\mathbb{Z}^2$
whose cells are colored white (`false`) or black (`true`). At each step:
* on a white cell, the ant turns $90^\circ$ clockwise, flips the cell to black, and moves forward
  one unit;
* on a black cell, the ant turns $90^\circ$ counter-clockwise, flips the cell to white, and moves
  forward one unit.

From an initially blank grid, the ant behaves chaotically for roughly $10{,}000$ steps before
settling at step $9{,}977$ into a recurrent $104$-step diagonal "highway" translating by
$(-2, -2)$ (or $(\pm 2, \pm 2)$ under rotation) every $104$ steps. While Bunimovich and Troubetzkoy
[BuTr92] proved that every trajectory is unbounded (from any initial coloring, finite or infinite),
the **highway conjecture** — that every *finitely* supported initial coloring eventually follows the
same $104$-step highway up to translation, $90^\circ$ rotation, and phase [Ga02, Ji26] — remains
open.

*References:*
- [Wikipedia: Langton's ant](https://en.wikipedia.org/wiki/Langton%27s_ant).
- [BuTr92] L. A. Bunimovich and S. E. Troubetzkoy, *Recurrence properties of Lorentz lattice gas
  cellular automata*, J. Stat. Phys. 67 (1992), 289–302.
- [Ga02] A. Gajardo, A. Moreira, E. Goles, *Complexity of Langton's ant*,
  Discrete Applied Mathematics 117 (2002), 41–50,
  [arXiv:nlin/0306022](https://arxiv.org/abs/nlin/0306022).
- [Ji26] A. Jillhewar, *Finite-Support Periodic Highways of Langton's Ant: Necessary Conditions,
  Transverse Exclusions, and Exact Search*, Research Square preprint (2026),
  [doi:10.21203/rs.3.rs-10516269/v1](https://doi.org/10.21203/rs.3.rs-10516269/v1).
-/

@[expose] public section

namespace LangtonsAnt

/-- The four cardinal headings of Langton's ant on $\mathbb{Z}^2$. -/
inductive Dir
  | north
  | east
  | south
  | west
  deriving DecidableEq, Repr

/-- Turn $90^\circ$ clockwise. -/
def Dir.turnRight : Dir → Dir
  | .north => .east
  | .east => .south
  | .south => .west
  | .west => .north

/-- Turn $90^\circ$ counter-clockwise. -/
def Dir.turnLeft : Dir → Dir
  | .north => .west
  | .west => .south
  | .south => .east
  | .east => .north

/-- Unit displacement vector for a cardinal direction on $\mathbb{Z}^2$. -/
def Dir.delta : Dir → ℤ × ℤ
  | .north => (0, 1)
  | .east => (1, 0)
  | .south => (0, -1)
  | .west => (-1, 0)

/-- Rotate a lattice point $90^\circ$ clockwise on $\mathbb{Z}^2$. -/
def rot90 (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.2, -p.1)

/-- Rotating a unit heading vector $90^\circ$ clockwise matches turning right. -/
@[category API, AMS 37 68]
theorem rot90_delta (d : Dir) : rot90 d.delta = d.turnRight.delta := by
  cases d <;> rfl

/-- Full configuration of Langton's ant: cell coloring (`false` = white, `true` = black),
position on $\mathbb{Z}^2$, and current heading. -/
structure State where
  /-- Cell coloring on $\mathbb{Z}^2$: `false` is white, `true` is black. -/
  grid : ℤ × ℤ → Bool
  /-- Current lattice position of the ant. -/
  pos : ℤ × ℤ
  /-- Current cardinal heading of the ant. -/
  dir : Dir

/-- One step of Langton's ant: turn right on white (`false`) or left on black (`true`),
flip the current cell's color, and step one unit forward in the new direction. -/
def step (s : State) : State :=
  let c := s.grid s.pos
  let dir' := if c then s.dir.turnLeft else s.dir.turnRight
  let grid' := fun p => if p = s.pos then !c else s.grid p
  let d := dir'.delta
  ⟨grid', (s.pos.1 + d.1, s.pos.2 + d.2), dir'⟩

/-- Iterated evolution of Langton's ant from an initial configuration `init`. -/
def run (init : State) : ℕ → State
  | 0 => init
  | t + 1 => step (run init t)

/-- Standard initially all-white grid with the ant at $(0, 0)$ facing north. -/
def blankInit : State :=
  ⟨fun _ => false, (0, 0), .north⟩

@[simp, category API, AMS 37 68]
theorem run_zero (init : State) : run init 0 = init := rfl

@[simp, category API, AMS 37 68]
theorem run_succ (init : State) (t : ℕ) : run init (t + 1) = step (run init t) := rfl

/-- Sanity check: the first $8$ positions from `blankInit`, exercising both clockwise turns on
white cells and the counter-clockwise turn on returning to the flipped origin at $t = 4$. -/
@[category test, AMS 37 68]
theorem blank_positions_prefix :
    (List.range 8).map (fun t => (run blankInit t).pos) =
      [(0, 0), (1, 0), (1, -1), (0, -1), (0, 0), (-1, 0), (-1, 1), (0, 1)] := by
  decide

/-- Every step of Langton's ant flips the checkerboard parity of the ant's position. -/
@[category API, AMS 37 68]
theorem step_parity (s : State) :
    ((step s).pos.1 + (step s).pos.2) % 2 ≠ (s.pos.1 + s.pos.2) % 2 := by
  obtain ⟨g, ⟨x, y⟩, d⟩ := s
  cases d <;> cases h : g (x, y) <;>
    simp [step, h, Dir.turnLeft, Dir.turnRight, Dir.delta] <;> omega

/-- Langton's ant is time-reversible: `step` is a bijection on `State`. -/
@[category API, AMS 37 68]
theorem step_bijective : Function.Bijective step := by
  constructor
  · rintro ⟨g, ⟨x, y⟩, d⟩ ⟨g', ⟨x', y'⟩, d'⟩ h
    simp only [step, State.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨hg, ⟨hx, hy⟩, hd⟩ := h
    rw [hd] at hx hy
    obtain rfl : x = x' := by omega
    obtain rfl : y = y' := by omega
    have hc : g = g' := by
      funext p
      have := congrFun hg p
      by_cases hp : p = (x, y) <;> simp_all
    subst hc
    cases h : g (x, y) <;> cases d <;> cases d' <;> simp_all [Dir.turnLeft, Dir.turnRight]
  · rintro ⟨g, ⟨x, y⟩, d⟩
    -- the ant came from the cell `q` behind it, and the colour left at `q` tells how it turned
    let q : ℤ × ℤ := (x - d.delta.1, y - d.delta.2)
    refine ⟨⟨fun p ↦ if p = q then !g q else g p, q,
      if g q then d.turnLeft else d.turnRight⟩, ?_⟩
    have hd : (if !g q then (if g q then d.turnLeft else d.turnRight).turnLeft
        else (if g q then d.turnLeft else d.turnRight).turnRight) = d := by
      cases g q <;> cases d <;> rfl
    simp only [step, ite_true, hd, State.mk.injEq, and_true, Bool.not_not]
    refine ⟨funext fun p ↦ ?_, by simp [q]⟩
    by_cases hp : p = q <;> simp [hp]

/-- **Unboundedness (Bunimovich–Troubetzkoy).** From any initial configuration (finite or
infinite), Langton's ant visits cells arbitrarily far from the origin ([BuTr92]). -/
@[category textbook, AMS 37 68]
theorem trajectory_unbounded (init : State) (B : ℕ) :
    ∃ t : ℕ, B < (run init t).pos.1.natAbs + (run init t).pos.2.natAbs := by
  by_contra! hB
  generalize hs : run init = s at hB
  have hstep (t : ℕ) : s (t + 1) = step (s t) := by rw [← hs, run_succ]
  -- Take a cell `c` that is visited infinitely often and maximises `c.1 + c.2`.
  have hbox (t : ℕ) : (s t).pos ∈ Finset.Icc ((-B, -B) : ℤ × ℤ) (B, B) := by
    have := hB t
    simp only [Finset.mem_Icc, Prod.le_def]
    omega
  have hne : ∃ c, ∃ᶠ t in Filter.atTop, (s t).pos = c := ((Finset.frequently_exists _).1 <|
    Filter.Frequently.of_forall fun t => ⟨_, hbox t, rfl⟩).imp fun _ => And.right
  have hfin : {c | ∃ᶠ t in Filter.atTop, (s t).pos = c}.Finite :=
    (Finset.finite_toSet _).subset fun c hc => hc.exists.elim fun t ht => ht ▸ hbox t
  obtain ⟨c, hc, hmax⟩ := hfin.exists_maximalFor (fun c => c.1 + c.2) _ hne
  have hout (d : ℤ × ℤ) (hd : c.1 + c.2 < d.1 + d.2) : ∀ᶠ t in Filter.atTop, (s t).pos ≠ d :=
    Filter.not_frequently.1 fun h => (hmax h hd.le).not_gt hd
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1
    ((hout (c.1 + 1, c.2) (by simp)).and (hout (c.1, c.2 + 1) (by simp)))
  -- The axis of the heading alternates, so it is determined by the parity of the position.
  have hpar (t : ℕ) : ((s t).dir.delta.1 + (s t).pos.1 + (s t).pos.2) % 2 =
      ((s 0).dir.delta.1 + (s 0).pos.1 + (s 0).pos.2) % 2 := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [← ih, hstep, step]
      cases (s t).dir <;> cases (s t).grid (s t).pos <;>
        simp [Dir.delta, Dir.turnLeft, Dir.turnRight] <;> omega
  -- Hence `c` has the same colour at every late visit, but each visit flips it.
  obtain ⟨g, hg⟩ : ∃ g, ∀ t > T, (s t).pos = c → (s t).grid c = g := by
    refine ⟨((s 0).dir.delta.1 + (s 0).pos.1 + (s 0).pos.2 + c.1 + c.2) % 2 = 0, ?_⟩
    rintro (_ | t) ht h
    · omega
    have h₀ := hT t (by omega)
    have h₁ : (s (t + 1)).pos = (s t).pos + (s (t + 1)).dir.delta := by rw [hstep]; rfl
    have h₂ := hT (t + 1 + 1) (by omega)
    have h₃ := hpar (t + 1)
    rw [hstep, step] at h₂
    cases hd : (s (t + 1)).dir <;> cases hg : (s (t + 1)).grid c <;>
      simp [hd, hg, h, Dir.delta, Dir.turnLeft, Dir.turnRight, Prod.ext_iff] at h₀ h₁ h₂ h₃ ⊢
    all_goals omega
  obtain ⟨t₁, h₁, hc₁⟩ := Filter.frequently_atTop.1 hc (T + 1)
  have hflip (t : ℕ) (ht : t₁ < t) : (s t).grid c ≠ g := by
    induction t, ht using Nat.le_induction with
    | base => simp [hstep, step, hc₁, hg t₁ h₁ hc₁]
    | succ t ht ih =>
      have : c ≠ (s t).pos := fun h => ih (hg t (by omega) h.symm)
      simpa [hstep, step, this] using ih
  obtain ⟨t₂, h₂, hc₂⟩ := Filter.frequently_atTop.1 hc (t₁ + 1)
  exact hflip t₂ h₂ (hg t₂ (by omega) hc₂)

/-- **Highway conjecture.** From any initial configuration with finitely many black cells,
Langton's ant eventually follows the same $104$-step periodic highway pattern as from `blankInit`
(which enters the periodic highway at step $9{,}977$, so step $10{,}400$ lies well inside it), up
to translation, $90^\circ$ rotation, and phase along the cycle. Note that successive positions
determine the headings and turns along the path
([Gajardo, Moreira, and Goles, §1.2](https://arxiv.org/abs/nlin/0306022);
[Jillhewar, Conjecture 1.1 and Appendix A](https://doi.org/10.21203/rs.3.rs-10516269/v1)). -/
@[category research open, AMS 37 68]
theorem highway_conjecture (init : State) (hfin : {p | init.grid p = true}.Finite) :
    ∃ t₀ : ℕ, ∃ k : Fin 4, ∃ phase : Fin 104, ∃ shift : ℤ × ℤ,
      ∀ n : ℕ,
        (run init (t₀ + n)).pos =
          shift + rot90^[k.val] (run blankInit (10400 + phase.val + n)).pos := by
  sorry

end LangtonsAnt
