-- Specialized from UnitDistance.MixedTower.Overlap.Positivity (see lean/NOTICE).
module

public import UnitDistance.BinaryTower.ProfileDirect.Overlap.GapKernel

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

noncomputable section
open MeasureTheory Set

namespace UnitDistance.BinaryTower.ProfileDirect.Witness.Overlap

/-- Restore the mixed difference of autocorrelations before applying
the signed contraction. -/
theorem integral_contraction :
    (∫ u : ℝ, ∑ i, ∑ j, ∑ k, ∑ l,
      pairOverlapCoefficientProduct i j k l * integrand i j k l u) =
    pairArchScale * pairOverlapRemainderContribution := by
  rw [integral_four (fun i j k l u => pairOverlapCoefficientProduct i j k l *
    integrand i j k l u) (fun i j k l => (integrable_integrand i j k l).const_mul _)]
  unfold pairOverlapRemainderContribution
  simp_rw [integral_const_mul,integral_integrand,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => mul_left_comm _ _ _

end UnitDistance.BinaryTower.ProfileDirect.Witness.Overlap

namespace UnitDistance.BinaryTower.ProfileDirect.Witness
open Overlap

theorem pairOverlapRemainderContribution_nonneg : 0 ≤ pairOverlapRemainderContribution := by
  apply nonneg_of_mul_nonneg_right _ pairArchScale_pos
  rw [← integral_contraction]
  apply integral_nonneg
  intro u
  exact gram (Real.exp u) (Real.exp (-u))

end UnitDistance.BinaryTower.ProfileDirect.Witness
