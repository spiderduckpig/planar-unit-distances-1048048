module

public import UnitDistance.Octic.Short.Three
public import UnitDistance.GroupAugmentationFoxDerivative

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# The native tame relation at a prime of norm five

The derivative at a commuting pair with involutive inertia is exactly
the swapped pair of augmentation generators, even before passing to
the associated graded algebra.
-/

noncomputable section
namespace UnitDistance.Octic.Short.Tame
open GroupAugmentation

abbrev τ : FreeGroup (Fin 2) := FreeGroup.of 0
abbrev φ : FreeGroup (Fin 2) := FreeGroup.of 1
def rel : FreeGroup (Fin 2) := φ * τ * (τ^5 * φ)⁻¹

variable {P : Type} [Group P] (a : Fin 2 → P)

theorem derivative_eq (u v : FreeGroup (Fin 2))
    (he : FreeGroup.lift a u = FreeGroup.lift a v) (i : Fin 2) :
    foxDerivative K P a (u*v⁻¹) i =
      foxDerivative K P a u i - foxDerivative K P a v i := by
  rw [foxDerivative_mul,foxDerivative_inv,mul_neg,← mul_assoc,delta_mul,he,
    mul_inv_cancel,delta_one,one_mul,sub_eq_add_neg]

theorem derivative_sq (u : FreeGroup (Fin 2)) (hu : FreeGroup.lift a u = 1) (i : Fin 2) :
    foxDerivative K P a (u^2) i = 0 := by
  rw [sq,foxDerivative_mul,hu,delta_one,one_mul,doubled]

variable (hs : a 0 ^ 2 = 1) (hc : a 1 * a 0 = a 0 * a 1)

include hs
theorem five : FreeGroup.lift a (τ^5) = a 0 := by
  rw [map_pow,τ,FreeGroup.lift_apply_of,show 5 = 2*2+1 by rfl,pow_succ,pow_mul,hs,one_pow,one_mul]

theorem derivative_five (i : Fin 2) :
    foxDerivative K P a (τ^5) i = foxDerivative K P a τ i := by
  have he : FreeGroup.lift a (τ^2) = 1 := by rw [map_pow,τ,FreeGroup.lift_apply_of,hs]
  rw [show 5 = 2*2+1 by rfl,pow_succ,pow_mul,foxDerivative_mul,
    derivative_sq _ _ he,map_pow,he,one_pow,delta_one,one_mul,zero_add]

include hc

theorem eval : FreeGroup.lift a (φ * τ) = FreeGroup.lift a (τ^5 * φ) := by
  rw [map_mul,map_mul,five _ hs,φ,τ,FreeGroup.lift_apply_of,FreeGroup.lift_apply_of,hc]

theorem cycle : foxMap K P a (foxDerivative K P a rel) = 0 := by
  rw [foxDerivative_fundamental,rel,map_mul,map_inv,eval _ hs hc,mul_inv_cancel,delta_one,sub_self]

theorem first : foxDerivative K P a rel 0 = letter (a 1) := by
  rw [rel,derivative_eq a _ _ (eval _ hs hc),foxDerivative_mul,foxDerivative_mul,
    derivative_five _ hs]
  simp [φ,τ,letter]

theorem second : foxDerivative K P a rel 1 = letter (a 0) := by
  rw [rel,derivative_eq a _ _ (eval _ hs hc),foxDerivative_mul,foxDerivative_mul,
    derivative_five _ hs,five _ hs]
  simp [φ,τ,letter,sub_eq_add_neg,neg_eq,add_comm]

end UnitDistance.Octic.Short.Tame
