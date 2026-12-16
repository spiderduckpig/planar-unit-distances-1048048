-- Specialized from UnitDistance.MixedTower.Overlap.Balance (see lean/NOTICE).
-- Adapted from UnitDistance.PairOverlapHyperbola (see lean/NOTICE).
module

public import UnitDistance.PairOverlapHyperbolaRemainder

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

noncomputable section
open MeasureTheory Set

namespace UnitDistance.BinaryTower.ProfileDirect.Witness.Overlap

private theorem pairHyperbola_shift_first {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (u : ℝ) :
    X * Real.exp (2 * (u + (Real.log Y - Real.log X) / 4)) =
      pairHyperbolaMean X Y * Real.exp (2 * u) := by
  rw [show 2 * (u + (Real.log Y - Real.log X) / 4) =
      2 * u + (Real.log Y - Real.log X) / 2 by ring,
    Real.exp_add]
  have hm : X * Real.exp ((Real.log Y - Real.log X) / 2) =
      pairHyperbolaMean X Y := by
    calc
      X * Real.exp ((Real.log Y - Real.log X) / 2) =
          Real.exp (Real.log X) *
            Real.exp ((Real.log Y - Real.log X) / 2) := by rw [Real.exp_log hX]
      _ = pairHyperbolaMean X Y := by
        unfold pairHyperbolaMean
        rw [← Real.exp_add]
        congr 1
        ring
  rw [← hm]
  ring

private theorem pairHyperbola_shift_second {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (u : ℝ) :
    Y * Real.exp (-2 * (u + (Real.log Y - Real.log X) / 4)) =
      pairHyperbolaMean X Y * Real.exp (-2 * u) := by
  rw [show -2 * (u + (Real.log Y - Real.log X) / 4) =
      -2 * u + (Real.log X - Real.log Y) / 2 by ring,
    Real.exp_add]
  have hm : Y * Real.exp ((Real.log X - Real.log Y) / 2) =
      pairHyperbolaMean X Y := by
    calc
      Y * Real.exp ((Real.log X - Real.log Y) / 2) =
          Real.exp (Real.log Y) *
            Real.exp ((Real.log X - Real.log Y) / 2) := by rw [Real.exp_log hY]
      _ = pairHyperbolaMean X Y := by
        unfold pairHyperbolaMean
        rw [← Real.exp_add]
        congr 1
        ring
  rw [← hm]
  ring

def unbalanced (A B X Y u : ℝ) :=
  (1 - pairHyperbolaFirstFactor A X u) * (1 - pairHyperbolaSecondFactor B Y u)

theorem shift {A B X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) (u : ℝ) :
    unbalanced A B X Y (u + (Real.log Y - Real.log X) / 4) =
      pairHyperbolaRemainderIntegrand A B (pairHyperbolaMean X Y) u := by
  unfold unbalanced pairHyperbolaRemainderIntegrand pairHyperbolaFirstFactor
    pairHyperbolaSecondFactor
  rw [pairHyperbola_shift_first hX hY,pairHyperbola_shift_second hX hY]

theorem integral_unbalanced {A B X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    (∫ u, unbalanced A B X Y u) = pairHyperbolaRemainder A B (pairHyperbolaMean X Y) := by
  rw [← integral_add_right_eq_self (unbalanced A B X Y) ((Real.log Y - Real.log X) / 4)]
  exact integral_congr_ae (Filter.Eventually.of_forall (shift hX hY))

theorem integrable_unbalanced {A B X Y : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hX : 0 < X)
    (hY : 0 < Y) (hXY : pairHyperbolaMean X Y ≤ 1) :
    Integrable (unbalanced A B X Y) := by
  let c := (Real.log Y - Real.log X) / 4
  have h := integrable_pairHyperbolaRemainderIntegrand hA hB (pairHyperbolaMean_pos X Y) hXY
  apply (h.comp_add_right (-c)).congr
  filter_upwards with u
  exact (shift hX hY (u + -c)).symm.trans (by change unbalanced A B X Y (u + -c + c) = _; simp)

end UnitDistance.BinaryTower.ProfileDirect.Witness.Overlap
