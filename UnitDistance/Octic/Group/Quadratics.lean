module

public import UnitDistance.Octic.Group.Table

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

/-!
# Kernel checks for local coordinates and quadratic initials

All labelled rows are computed from the actual vectors. The mask table is
only a cache for evaluating the cubic equations. No elimination result is
imported as a hypothesis.
-/

noncomputable section
namespace UnitDistance.Octic.Test.Table
open Sqrt241.Magnus

theorem row_eq (i : Fin 44) : initial inputs (label i) = row i := by
  funext j k
  revert i j k
  decide +kernel

theorem coverDy : ∀ (i : Fin 2) (j k : Fin 4), j ≤ k → ∃ r, label r = .inl (i,j,k) := by
  decide +kernel

theorem coverTame : ∀ (i : Fin 7) (j k : Fin 2), j ≤ k →
    ∃ r, label r = .inr (.inl (i,j,k)) := by decide +kernel

theorem coverCyc : ∀ i, ∃ r, label r = .inr (.inr i) := by decide +kernel

theorem dy_a : ∀ (i : Fin 2) (j k : Fin 4),
    dyadic i k.succ (inputs.a i j) = if j=k then 1 else 0 := by decide +kernel

theorem dy_ap : ∀ (i : Fin 2) (j : Fin 4), dyadic i j.succ (inputs.p i) = 0 := by
  decide +kernel

theorem dy_pp : ∀ i, dyadic i 0 (inputs.p i) = 1 := by decide +kernel

theorem tame_t : ∀ i j k, tame i k (inputs.t i j) = if j=k then 1 else 0 := by
  decide +kernel

theorem cyclic_c : ∀ i, cyclic i (inputs.c i) = 1 := by decide +kernel

theorem inverse : ∀ (i j : Fin 44), inv j (row i) = (Pi.single i (1 : K) : Fin 44 → K) j := by
  decide +kernel

theorem second_row : ∀ i j r, second i j (row r) = 0 := by decide +kernel

theorem dy_b : ∀ (i : Fin 2) (j k : Fin 4),
    second i k.succ (quadraticBracket (inputs.p i) (inputs.a i j)) =
      if j=k then 1 else 0 := by decide +kernel

theorem dy_br : ∀ (i : Fin 2) (j : Fin 4),
    second i j.succ (squareTensor (inputs.p i)) = 0 := by decide +kernel

theorem dy_rr : ∀ i, second i 0 (squareTensor (inputs.p i)) = 1 := by decide +kernel

end UnitDistance.Octic.Test.Table
