module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-!
# Dyadic presentations

The parameter `Q` is true for the fiber product with the quaternion field,
false for the smaller abelian inertia module. Group orders include the
unramified part of degree eight.
-/

namespace UnitDistance.MixedTower.Local

open scoped commutatorElement

/-- Generators, relations and order of the local group over the dyadic base. -/
structure Presentation (Q : Bool) (G : Type) [Group G] where
  a : G
  b : G
  c : G
  f : G
  card : Nat.card G = if Q then 8192 else 2048
  gen : Subgroup.closure (Set.range ![a,b,c,f]) = ⊤
  f_pow : f ^ 8 = 1
  a_pow : a ^ 4 = 1
  b_sq : b ^ 2 = 1
  c_sq : c ^ 2 = 1
  a₁_pow : ⁅f,a⁆ ^ 4 = 1
  a₂_sq : ⁅f,⁅f,a⁆⁆ ^ 2 = 1
  a₃_sq : ⁅f,⁅f,⁅f,a⁆⁆⁆ ^ 2 = 1
  b₁_sq : ⁅f,b⁆ ^ 2 = 1
  z_sq : ⁅a,⁅f,a⁆⁆ ^ 2 = 1
  a₄_eq : ⁅f,⁅f,⁅f,⁅f,a⁆⁆⁆⁆ = 1
  b₂_eq : ⁅f,⁅f,b⁆⁆ = 1
  fc : ⁅f,c⁆ = 1
  fz : ⁅f,⁅a,⁅f,a⁆⁆⁆ = 1
  a₁_sq_of_A : Q = false → ⁅f,a⁆ ^ 2 = 1
  z_eq_of_A : Q = false → ⁅a,⁅f,a⁆⁆ = 1
  commute : ∀ x ∈ ({b,c,⁅f,b⁆,⁅f,⁅f,a⁆⁆,⁅f,⁅f,⁅f,a⁆⁆⁆,⁅a,⁅f,a⁆⁆} : Set G),
    ∀ y ∈ ({a,⁅f,a⁆,b,c,⁅f,b⁆,⁅f,⁅f,a⁆⁆,⁅f,⁅f,⁅f,a⁆⁆⁆,⁅a,⁅f,a⁆⁆} : Set G), Commute x y

namespace Presentation

variable {Q : Bool} {G : Type} [Group G] (P : Presentation Q G)

abbrev a₁ := ⁅P.f,P.a⁆
abbrev a₂ := ⁅P.f,P.a₁⁆
abbrev a₃ := ⁅P.f,P.a₂⁆
abbrev b₁ := ⁅P.f,P.b⁆
abbrev z := ⁅P.a,P.a₁⁆

end Presentation

end UnitDistance.MixedTower.Local
