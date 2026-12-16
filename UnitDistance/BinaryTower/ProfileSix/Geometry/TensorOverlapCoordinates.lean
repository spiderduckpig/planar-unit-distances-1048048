-- Specialized from UnitDistance.MixedTower.Geometry.TensorOverlapCoordinates (see lean/NOTICE).
-- Adapted from UnitDistance.Sqrt241.Geometry.TensorOverlapCoordinates (see lean/NOTICE).
module

public import UnitDistance.TensorOverlapCoordinates
public import UnitDistance.BinaryTower.ProfileSix.Geometry.TensorEnergy
public import UnitDistance.BinaryTower.ProfileSix.Geometry.StudentMoments
public import UnitDistance.TensorProfiles
public import UnitDistance.BinaryTower.ProfileSix.Geometry.StudentProfiles

@[expose] public section
set_option backward.privateInPublic true

/-! Copy of `UnitDistance.TensorOverlapCoordinates` for the witness `UnitDistance.BinaryTower.ProfileSix.Witness`:
only its witness-dependent declarations, moved to `UnitDistance.BinaryTower.ProfileSix`;
generic declarations are used from the original. -/
set_option autoImplicit false


/-!
# Ordinary endpoint coordinates and product overlap laws

Regroup logarithmic displacements together with their corresponding Student
positions. This is an actual ordinary-volume equivalence. The two elementary
measure lemmas transport overlap laws and factor two independent densities.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace UnitDistance.BinaryTower.ProfileSix


namespace Witness

variable {β γ : Type*} [Fintype β] [Fintype γ]


/-- The first endpoint energy after the actual regrouping. -/
def tensorFirstEnergy (w : Witness.TensorEndpointCoordinates β γ) : ℝ :=
  (∑ i, compactEnergy (w.1 i)) + ∑ j, pairEnergy (w.2 j).2

/-- The second endpoint uses the literal normalized displacement. -/
def tensorSecondEnergy (w : Witness.TensorEndpointCoordinates β γ) : ℝ :=
  (∑ i, compactEnergy (w.1 i+1)) +
    ∑ j, pairEnergy ((w.2 j).2+Witness.reciprocalPairStep (w.2 j).1)


theorem measurable_tensorFirstEnergy :
    Measurable (tensorFirstEnergy (β := β) (γ := γ)) := by
  have hc := continuous_compactEnergy.measurable
  have hp := measurable_pairEnergy
  unfold tensorFirstEnergy
  fun_prop

theorem measurable_tensorSecondEnergy :
    Measurable (tensorSecondEnergy (β := β) (γ := γ)) := by
  have hc := continuous_compactEnergy.measurable
  have hp := measurable_pairEnergy
  have hs := Witness.measurable_reciprocalPairStep
  unfold tensorSecondEnergy
  fun_prop

end Witness
end UnitDistance.BinaryTower.ProfileSix
