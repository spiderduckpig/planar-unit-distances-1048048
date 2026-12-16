-- Specialized from UnitDistance.MixedTower.Geometry.StudentFourierDirection (see lean/NOTICE).
-- Adapted from UnitDistance.Sqrt241.Geometry.StudentFourierDirection (see lean/NOTICE).
module

public import UnitDistance.StudentFourierDirection
public import UnitDistance.BinaryTower.ProfileSix.Geometry.StudentFourierIntegrand
public import UnitDistance.BinaryTower.ProfileSix.Witness

@[expose] public section
set_option backward.privateInPublic true

/-! Copy of `UnitDistance.StudentFourierDirection` for the witness `UnitDistance.BinaryTower.ProfileSix.Witness`:
only its witness-dependent declarations, moved to `UnitDistance.BinaryTower.ProfileSix`;
generic declarations are used from the original. -/
set_option autoImplicit false


/-! The extremal direction in the product of the two actual Euclidean tube balls. -/

namespace UnitDistance.BinaryTower.ProfileSix.Witness


noncomputable def studentTubeDirectionScale (z : ℂ) : ℝ := -(1/7)/‖z‖

noncomputable def studentFourDirection (ξ : ℂ × ℂ) : Fin 4 → ℝ :=
  ![studentTubeDirectionScale ξ.1*ξ.1.re, studentTubeDirectionScale ξ.1*ξ.1.im,
    studentTubeDirectionScale ξ.2*ξ.2.re, studentTubeDirectionScale ξ.2*ξ.2.im]

theorem studentFourPlanes_direction (ξ : ℂ × ℂ) :
    Witness.studentFourPlanes (studentFourDirection ξ) =
      (studentTubeDirectionScale ξ.1 • Witness.complexToStudentRealPlane ξ.1,
       studentTubeDirectionScale ξ.2 • Witness.complexToStudentRealPlane ξ.2) := by
  apply Prod.ext <;> ext i <;> fin_cases i <;>
    simp [Witness.studentFourPlanes, studentFourDirection, Witness.complexToStudentRealPlane]

theorem studentTubeDirection_norm_le (z : ℂ) :
    ‖studentTubeDirectionScale z • Witness.complexToStudentRealPlane z‖ ≤ 1/7 := by
  rw [norm_smul, Witness.complexToStudentRealPlane_norm, Real.norm_eq_abs]
  by_cases hz : ‖z‖ = 0
  · simp [hz]
  · simp [studentTubeDirectionScale, abs_div, abs_of_nonneg (norm_nonneg z),
      div_mul_cancel₀ _ hz]

theorem studentFourDirection_mem_tube (ξ : ℂ × ℂ) : studentFourTube (studentFourDirection ξ) := by
  unfold studentFourTube
  rw [studentFourPlanes_direction]
  exact ⟨studentTubeDirection_norm_le ξ.1, studentTubeDirection_norm_le ξ.2⟩

theorem studentTubeDirectionScale_dot (z : ℂ) :
    studentTubeDirectionScale z * (z.re^2+z.im^2) = -(1/7)*‖z‖ := by
  have hsq : z.re^2+z.im^2 = ‖z‖^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hsq]
  unfold studentTubeDirectionScale
  by_cases hz : ‖z‖ = 0
  · simp [hz]
  · field_simp

theorem studentFourDirection_dot (ξ : ℂ × ℂ) :
    (∑ i, Witness.studentFourFrequency ξ i*studentFourDirection ξ i) =
      -(1/7)*(‖ξ.1‖+‖ξ.2‖) := by
  have h₁ := studentTubeDirectionScale_dot ξ.1
  have h₂ := studentTubeDirectionScale_dot ξ.2
  simp [Witness.studentFourFrequency, studentFourDirection, Fin.sum_univ_succ]
  linear_combination h₁+h₂

/-- The exact positive Fourier exponent supplied by the certified radius and
the original normalization `sqrt(a)`. -/
noncomputable def studentFourierSigma : ℝ := 2*Real.pi*(1/7)/Real.sqrt a


theorem studentFourDirection_phase (ξ : ℂ × ℂ) :
    (2*Real.pi/Real.sqrt a)*
      (∑ i, Witness.studentFourFrequency ξ i*Witness.studentFourDirection ξ i) =
        -studentFourierSigma*(‖ξ.1‖+‖ξ.2‖) := by
  rw [Witness.studentFourDirection_dot]
  unfold studentFourierSigma
  ring

end UnitDistance.BinaryTower.ProfileSix.Witness
