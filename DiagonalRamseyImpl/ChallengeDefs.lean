module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.LiminfLimsup

/-!
# Shared Definitions for Diagonal Ramsey Upper Bound

This module mirrors the imports and public definitions of `Challenge.lean` byte-for-byte
so that `Solution.lean` proves declarations with definitionally identical types
while keeping `Challenge.lean` free of project-local imports.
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

end DiagonalRamsey
