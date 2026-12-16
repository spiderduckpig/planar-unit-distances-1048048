module

public import UnitDistance.BinaryTower.DirectDescent
public import Mathlib.GroupTheory.Perm.Cycle.Type

@[expose] public section

/-! The direct degree-eighteen field has odd class number. -/
namespace UnitDistance.BinaryTower.Direct
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open NumberField Polynomial
noncomputable section

open scoped nonZeroDivisors

theorem no_twotorsion (a : ClassGroup (𝓞 B)) (ha : a^2 = 1) : a = 1 := by
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective a
  apply (ClassGroup.mk0_eq_one_iff I.property).mpr
  apply Descent.principal_square (nonZeroDivisors.coe_ne_zero I)
  apply (ClassGroup.mk0_eq_one_iff (pow_mem I.property 2)).mp
  change ClassGroup.mk0 (I^2) = 1
  rw [map_pow,ha]

theorem classNumber_odd : Odd (classNumber B) := by
  rw [Nat.odd_iff]
  by_contra hn
  have h2 : 2 ∣ Fintype.card (ClassGroup (𝓞 B)) := by
    change 2 ∣ classNumber B
    omega
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card 2 h2
  have hs : a^2 = 1 := ha ▸ pow_orderOf_eq_one a
  rw [no_twotorsion a hs,orderOf_one] at ha
  contradiction

end

end UnitDistance.BinaryTower.Direct
