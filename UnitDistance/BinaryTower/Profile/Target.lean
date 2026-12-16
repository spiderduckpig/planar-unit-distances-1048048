-- Specialized from UnitDistance.MixedTower.Target (see lean/NOTICE).
-- Adapted from UnitDistance.Sqrt241.Target (see lean/NOTICE).
module

public import UnitDistance.Target

@[expose] public section
set_option backward.privateInPublic true


/-!
# The sequence target for the binary tower

Here and throughout we count unordered pairs using UnitDistance.unitPairs.
-/

open Filter

namespace UnitDistance.BinaryTower.Profile

noncomputable def increment : ℝ := 46390000 / 1000000000

noncomputable def exponent : ℝ := 1046390000 / 1000000000

theorem exponent_eq : exponent = 1 + increment := by
  norm_num [exponent, increment]

theorem increment_pos : 0 < increment := by norm_num [increment]

theorem increment_lt_one : increment < 1 := by norm_num [increment]

/-- The planar statement at exponent `1046390000/1000000000`. No theorem in this file proves it. -/
def Target : Prop :=
  ∃ U : ℕ → Finset ℂ,
    Tendsto (fun j => (U j).card) atTop atTop ∧
    Tendsto (fun j => UnitDistance.unitPairs (U j) / ((U j).card : ℝ) ^ exponent)
      atTop atTop

end UnitDistance.BinaryTower.Profile
