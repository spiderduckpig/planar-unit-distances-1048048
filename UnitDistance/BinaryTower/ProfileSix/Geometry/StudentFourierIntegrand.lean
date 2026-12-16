-- Specialized from UnitDistance.MixedTower.Geometry.StudentFourierIntegrand (see lean/NOTICE).
-- Adapted from UnitDistance.Sqrt241.Geometry.StudentFourierIntegrand (see lean/NOTICE).
module

public import UnitDistance.StudentFourierIntegrand
public import UnitDistance.StudentFourierCoordinates
public import UnitDistance.StudentFourierScaling
public import UnitDistance.BinaryTower.ProfileSix.Geometry.StudentComplexExtension
public import UnitDistance.BinaryTower.ProfileSix.Geometry.StudentComplexIntegral
public import UnitDistance.BinaryTower.ProfileSix.Geometry.StudentComplexMajorant
public import UnitDistance.BinaryTower.ProfileSix.Geometry.StudentComplexRealRestriction
public import UnitDistance.BinaryTower.ProfileSix.Witness

@[expose] public section
set_option backward.privateInPublic true

/-! Copy of `UnitDistance.StudentFourierIntegrand` for the witness `UnitDistance.BinaryTower.ProfileSix.Witness`:
only its witness-dependent declarations, moved to `UnitDistance.BinaryTower.ProfileSix`;
generic declarations are used from the original. -/
set_option autoImplicit false


/-! Integrable four-coordinate Fourier integrands on the actual complex tube. -/

open MeasureTheory

namespace UnitDistance.BinaryTower.ProfileSix.Witness


def studentFourTube (y : Fin 4 → ℝ) : Prop :=
  ‖(Witness.studentFourPlanes y).1‖ ≤ 1/7 ∧ ‖(Witness.studentFourPlanes y).2‖ ≤ 1/7

theorem studentFourTube_of_abs_le {y z : Fin 4 → ℝ}
    (h : ∀ i, |y i| ≤ |z i|) (hz : studentFourTube z) : studentFourTube y := by
  have hs (i : Fin 4) : (y i)^2 ≤ (z i)^2 := by
    nlinarith [h i, sq_abs (y i), sq_abs (z i), abs_nonneg (y i), abs_nonneg (z i)]
  constructor
  · have hnorm : ‖(Witness.studentFourPlanes y).1‖ ≤ ‖(Witness.studentFourPlanes z).1‖ := by
      nlinarith [Witness.studentFourPlanes_fst_norm_sq y, Witness.studentFourPlanes_fst_norm_sq z,
        hs 0, hs 1, norm_nonneg (Witness.studentFourPlanes y).1, norm_nonneg (Witness.studentFourPlanes z).1]
    exact hnorm.trans hz.1
  · have hnorm : ‖(Witness.studentFourPlanes y).2‖ ≤ ‖(Witness.studentFourPlanes z).2‖ := by
      nlinarith [Witness.studentFourPlanes_snd_norm_sq y, Witness.studentFourPlanes_snd_norm_sq z,
        hs 2, hs 3, norm_nonneg (Witness.studentFourPlanes y).2, norm_nonneg (Witness.studentFourPlanes z).2]
    exact hnorm.trans hz.2

theorem studentFourTube_update_zero {y : Fin 4 → ℝ} (hy : studentFourTube y) (i : Fin 4) :
    studentFourTube (Function.update y i 0) := by
  apply studentFourTube_of_abs_le (z := y) _ hy
  intro j
  by_cases hji : j=i <;> simp [Function.update, hji]

noncomputable def studentFourWeight (y x : Fin 4 → ℝ) : ℂ :=
  complexPairWeight (Witness.pairComplexShift (normalizedStudentPair (Witness.studentFourCoordinates x))
    (Witness.studentFourPlanes y))

theorem continuous_studentFourWeight (y : Fin 4 → ℝ) (hy : Witness.studentFourTube y) :
    Continuous (studentFourWeight y) :=
  (continuous_complexPairWeight_shift (Witness.studentFourPlanes y) hy.1 hy.2).comp
    Witness.continuous_studentFourCoordinates

theorem integrable_studentFourWeight (y : Fin 4 → ℝ) (hy : Witness.studentFourTube y) :
    Integrable (studentFourWeight y) :=
  Witness.studentFourCoordinates_measurePreserving.integrable_comp_of_integrable
    (integrable_complexPairWeight_shift (Witness.studentFourPlanes y) hy.1 hy.2)

theorem integral_norm_studentFourWeight_le (y : Fin 4 → ℝ) (hy : Witness.studentFourTube y) :
    (∫ x, ‖studentFourWeight y x‖) ≤ fourierTubeConstant*pairMass := by
  unfold studentFourWeight
  rw [Witness.studentFourCoordinates_measurePreserving.integral_comp'
    (fun z => ‖complexPairWeight (Witness.pairComplexShift (normalizedStudentPair z) (Witness.studentFourPlanes y))‖)]
  exact integral_norm_complexPairWeight_shift_le _ hy.1 hy.2


noncomputable def studentFourIntegrand (y ξ x : Fin 4 → ℝ) : ℂ :=
  studentFourWeight y x * Witness.studentFourKernel ξ x

@[simp] theorem norm_studentFourIntegrand (y ξ x : Fin 4 → ℝ) :
    ‖studentFourIntegrand y ξ x‖ = ‖studentFourWeight y x‖ := by
  simp [studentFourIntegrand]

theorem integrable_studentFourIntegrand (y ξ : Fin 4 → ℝ) (hy : Witness.studentFourTube y) :
    Integrable (studentFourIntegrand y ξ) :=
  (integrable_studentFourWeight y hy).norm.mono'
    ((continuous_studentFourWeight y hy).mul
      (Witness.continuous_studentFourKernel ξ)).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun _ => (norm_studentFourIntegrand _ _ _).le))

end UnitDistance.BinaryTower.ProfileSix.Witness
