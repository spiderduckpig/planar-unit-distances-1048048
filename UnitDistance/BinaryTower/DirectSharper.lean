module

public import UnitDistance.BinaryTower.DirectRepeatedPrice

@[expose] public section

/-! At the earlier recurrence threshold the stronger cutoffs lose their slack. -/
namespace UnitDistance.BinaryTower.DirectGrowth
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

namespace Sharper

set_option maxRecDepth 30000
set_option maxHeartbeats 130000000

abbrev cut := cut10

def t : ℚ := 2071/10000
def plan : Plan := ⟨t,28,41,by decide +kernel,by decide +kernel⟩

theorem compatible_new : compatible 10 cut discounts10 = true := by decide +kernel

theorem terms : HasSum (fun n : ℕ => (cut.weight t n : ℝ)) (cut.total t : ℝ) :=
  cut.all_terms plan.pos plan.lt

def localCost (P : Plan) (f : ℕ) (C : Cut) (L : List Row) :=
  f*(P.t^2+C.total P.t - P.saving (L.map changeRow))

def balance (P : Plan) : ℚ := 1-9*P.t+2*P.t^2/(1+P.t)-P.t^2*(1-(P.t/(1+P.t))^6) +
  localCost P 8 cut8 discounts8 + localCost P 10 cut discounts10

theorem control : balance directPlan < 0 := by decide +kernel

theorem price : 370491/10^6 < localCost plan 8 cut8 discounts8 ∧
    465340/10^6 < localCost plan 10 cut discounts10 := by decide +kernel

theorem slack : 105/10^6 < balance plan := by
  have hp := price
  unfold balance
  apply lt_of_lt_of_le _ (add_le_add (add_le_add le_rfl hp.1.le) hp.2.le)
  decide +kernel

theorem recurrence : let r := (99999/100000)/t
    0 < r ∧ r*t < 1 ∧ 4*(r+1) ≤ r^2 := by decide +kernel

end Sharper

end UnitDistance.BinaryTower.DirectGrowth
