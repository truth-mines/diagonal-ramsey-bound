module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.LiminfLimsup

/-!
# Eventual Upper Bound `R(k, k) ≤ ⌊(623 / 200) ^ k⌋` for Diagonal Ramsey Numbers

This challenge file states the machine-checked eventual exponential upper bound
`R(k, k) ≤ ⌊(623 / 200) ^ k⌋ = ⌊3.115 ^ k⌋` for two-colour diagonal Ramsey numbers
(Erdős Problem #77), together with definition-fidelity certifications:

- **Definitions** (local definitions built over Mathlib primitives `SimpleGraph`, `Finset`, `sInf`):
  - `EventualUpper b`: there exists `K : ℕ` such that for all `k ≥ K` and every `n : ℕ` with
    `b ^ k < (n : ℝ) + 1`, every `SimpleGraph (Fin n)` contains a `k`-clique or a `k`-independent
    set.
  - `ForcesMono k n`: every two-colouring of pairs `{x, y}` on `Fin n` (encoded via
    `colour : Fin n → Fin n → Bool` read on `x < y`) contains a monochromatic `k`-element subset.
  - `diagonalRamseyNumber k`: `sInf {n : ℕ | ForcesMono k n}`.
- **Definition-fidelity certifications**: `forcesMono_iff_simpleGraph`,
  `diagonalRamseyNumber_isLeast`, `diagonalRamseyNumber_one`, `diagonalRamseyNumber_two`, and
  `diagonalRamseyNumber_three`.
- **Main upper-bound theorems**: `diagonal_ramsey`, `ramsey_two_edge_colours`,
  `diagonalRamseyNumber_le_floor`, and `diagonalRamseyNumber_growth_rate`.

## Scope notes

- The threshold `K : ℕ` is existential and non-effective.
- `diagonalRamseyNumber_le_floor` certifies that `(diagonalRamseyNumber k : ℝ) ^ ((k : ℝ)⁻¹)` is
  eventually bounded in `[0, 623 / 200]`, so the `ℝ`-valued `Filter.limsup` in
  `diagonalRamseyNumber_growth_rate` is non-degenerate.
- Scope boundary: this repository establishes an eventual upper bound on two-colour diagonal
  Ramsey numbers; it provides no explicit `K`, no lower bound, no off-diagonal or multicolour
  bounds, and does not resolve the existence or value of `lim_{k → ∞} R(k, k) ^ (1 / k)`.
-/

@[expose] public section

namespace DiagonalRamsey

/-- `EventualUpper b` states that there exists `K : ℕ` such that for all `k ≥ K` and `n : ℕ`
with `b ^ k < (n : ℝ) + 1`, every `SimpleGraph (Fin n)` has a `k`-clique or a `k`-independent
set. -/
def EventualUpper (b : ℝ) : Prop :=
  ∃ K : ℕ, ∀ k n : ℕ, K ≤ k → b ^ k < (n : ℝ) + 1 →
    ∀ G : SimpleGraph (Fin n), ∃ S : Finset (Fin n), G.IsNClique k S ∨ Gᶜ.IsNClique k S

/-- `ForcesMono k n` states that every two-colouring of pairs `{x, y}` on `Fin n` (read on `x < y`)
contains a monochromatic `k`-element subset. -/
def ForcesMono (k n : ℕ) : Prop :=
  ∀ colour : Fin n → Fin n → Bool,
    ∃ s : Finset (Fin n), s.card = k ∧
      ∃ b : Bool, ∀ x ∈ s, ∀ y ∈ s, x < y → colour x y = b

/-- The two-colour diagonal Ramsey number `R(k, k)`, defined as the least `n : ℕ` such that
`ForcesMono k n`. -/
noncomputable def diagonalRamseyNumber (k : ℕ) : ℕ :=
  sInf {n : ℕ | ForcesMono k n}

/-! ### Definition-Fidelity Certifications -/

/-- `ForcesMono k n` is equivalent to the `SimpleGraph` clique/independent-set formulation for all
`k` and `n`. -/
theorem forcesMono_iff_simpleGraph (k n : ℕ) :
    ForcesMono k n ↔
      ∀ G : SimpleGraph (Fin n), ∃ S : Finset (Fin n), G.IsNClique k S ∨ Gᶜ.IsNClique k S := by
  sorry

/-- For every `k : ℕ`, `diagonalRamseyNumber k` is the least natural number `n` satisfying
`ForcesMono k n` (in particular, `{n : ℕ | ForcesMono k n}` is nonempty). -/
theorem diagonalRamseyNumber_isLeast (k : ℕ) :
    IsLeast {n : ℕ | ForcesMono k n} (diagonalRamseyNumber k) := by
  sorry

/-- Exact small Ramsey anchor `R(1, 1) = 1`. -/
theorem diagonalRamseyNumber_one : diagonalRamseyNumber 1 = 1 := by
  sorry

/-- Exact small Ramsey anchor `R(2, 2) = 2`. -/
theorem diagonalRamseyNumber_two : diagonalRamseyNumber 2 = 2 := by
  sorry

/-- Exact small Ramsey anchor `R(3, 3) = 6`. -/
theorem diagonalRamseyNumber_three : diagonalRamseyNumber 3 = 6 := by
  sorry

/-! ### Main Eventual Upper-Bound Theorems -/

/-- Eventual `SimpleGraph` Ramsey upper bound with base `623 / 200 = 3.115`. -/
theorem diagonal_ramsey : EventualUpper (623 / 200) := by
  sorry

/-- Two-edge-colouring form: for all sufficiently large `k`, `⌊(623 / 200) ^ k⌋` vertices force a
monochromatic `k`-subset. -/
theorem ramsey_two_edge_colours :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ForcesMono k ⌊(623 / 200 : ℝ) ^ k⌋₊ := by
  sorry

/-- For all sufficiently large `k`, `R(k, k) ≤ ⌊(623 / 200) ^ k⌋`. -/
theorem diagonalRamseyNumber_le_floor :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → diagonalRamseyNumber k ≤ ⌊(623 / 200 : ℝ) ^ k⌋₊ := by
  sorry

/-- Asymptotic growth-rate bound: `limsup_{k → ∞} R(k, k) ^ (1 / k) ≤ 623 / 200`. -/
theorem diagonalRamseyNumber_growth_rate :
    Filter.limsup (fun k : ℕ => (diagonalRamseyNumber k : ℝ) ^ ((k : ℝ)⁻¹)) Filter.atTop ≤
      623 / 200 := by
  sorry

end DiagonalRamsey
