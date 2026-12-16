-- Specialized from UnitDistance.MixedTower.Numerics.PairTransfer (see lean/NOTICE).
-- Adapted from UnitDistance.Sqrt241.Numerics.PairTransfer (see lean/NOTICE).
module

public import UnitDistance.BinaryTower.ProfileSix.Witness
public import UnitDistance.PairOverlapCoarseLower
public import UnitDistance.BinaryTower.ProfileSix.Geometry.StudentOverlap

@[expose] public section
set_option backward.privateInPublic true


/-! Archimedean scale and target for the half-step radial expansion. -/

noncomputable section
open MeasureTheory

namespace UnitDistance.BinaryTower.ProfileSix.Witness.Bounds

def pairArchScale : ℝ := Real.pi ^ 2 / a ^ 2

theorem pairArchScale_pos : 0 < pairArchScale := by
  unfold pairArchScale
  positivity [witness_basic.2.1, Real.pi_pos]

def pairOverlapNormalizedLower : ℝ := 368942570000 / 10 ^ 9

end UnitDistance.BinaryTower.ProfileSix.Witness.Bounds
