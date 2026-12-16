module

public import UnitDistance.BinaryTower.DirectRepeat

@[expose] public section

/-! All rotated tickets are distinct. Reversing the commutator order
leaves the two certified amounts unchanged. -/
namespace UnitDistance.BinaryTower.DirectGrowth
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

set_option maxRecDepth 32000
set_option maxHeartbeats 120000000

theorem repeated_8 : compatible 8 cut8 discounts8 = true := by decide +kernel

theorem reordered_8 : amount 8 cut8 (discounts8.map changeRow) = amount 8 cut8 discounts8 :=
  by decide +kernel

theorem repeated_10 : compatible 10 cut10 discounts10 = true := by decide +kernel

theorem reordered_10 : amount 10 cut10 (discounts10.map changeRow) = amount 10 cut10 discounts10 :=
  by decide +kernel

end UnitDistance.BinaryTower.DirectGrowth
