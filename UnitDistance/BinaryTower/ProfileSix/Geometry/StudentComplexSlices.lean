-- Specialized from UnitDistance.MixedTower.Geometry.StudentComplexSlices (see lean/NOTICE).
-- Adapted from UnitDistance.Sqrt241.Geometry.StudentComplexSlices (see lean/NOTICE).
module

public import UnitDistance.StudentComplexSlices
public import UnitDistance.BinaryTower.ProfileSix.Geometry.StudentComplexDecay
public import UnitDistance.StudentFourierPhase
public import UnitDistance.BinaryTower.ProfileSix.Geometry.StudentComplexCoordinates
public import UnitDistance.BinaryTower.ProfileSix.Geometry.StudentComplexExtension
public import UnitDistance.BinaryTower.ProfileSix.Geometry.StudentComplexMajorant
public import UnitDistance.BinaryTower.RelativePoly
public import UnitDistance.BinaryTower.RelativeTube
public import UnitDistance.BinaryTower.ProfileSix.Geometry.StudentProfiles
public import UnitDistance.BinaryTower.ProfileSix.Witness

@[expose] public section
set_option backward.privateInPublic true

/-! Copy of `UnitDistance.StudentComplexSlices` for the witness `UnitDistance.BinaryTower.ProfileSix.Witness`:
only its witness-dependent declarations, moved to `UnitDistance.BinaryTower.ProfileSix`;
generic declarations are used from the original. -/
set_option autoImplicit false


/-!
# Actual one-coordinate Student contours

The scalar slice is an actual coordinate restriction of the published complex
extension. Its holomorphy and polynomial decay are proved here, so the contour
identity has only geometric tube membership as an input.
-/

open MeasureTheory Set

namespace UnitDistance.BinaryTower.ProfileSix.Witness


noncomputable def complexPairWeightFstSlice (z : Witness.StudentComplexPlane × Witness.StudentComplexPlane)
    (i : Fin 2) (w : ℂ) : ℂ := complexPairWeight (Function.update z.1 i w, z.2)

noncomputable def complexPairWeightSndSlice (z : Witness.StudentComplexPlane × Witness.StudentComplexPlane)
    (i : Fin 2) (w : ℂ) : ℂ := complexPairWeight (z.1, Function.update z.2 i w)

private theorem differentiable_update (z : Witness.StudentComplexPlane) (i : Fin 2) :
    Differentiable ℂ (fun w : ℂ => Function.update z i w) := by
  intro w
  apply differentiableAt_pi.mpr
  intro j
  by_cases hji : j=i
  · simp [Function.update, hji]
  · simp [Function.update, hji]

/-- Holomorphy of the actual scalar slice, with no analytic assumption. -/
theorem complexPairWeightFstSlice_differentiableAt
    (z : Witness.StudentComplexPlane × Witness.StudentComplexPlane) (i : Fin 2) (w : ℂ)
    (hw : ‖Witness.studentRealPlaneUpdate (Witness.studentComplexPlaneImag z.1) i w.im‖ ≤ 1/7)
    (hz2 : ‖Witness.studentComplexPlaneImag z.2‖ ≤ 1/7) :
    DifferentiableAt ℂ (complexPairWeightFstSlice z i) w := by
  have hdiff := complexPairWeight_differentiableAt_of_mem_tube (Function.update z.1 i w, z.2)
    (by exact ⟨by simpa only [Witness.studentComplexPlaneImag_update] using hw, hz2⟩)
  exact hdiff.comp w ((differentiable_update z.1 i).differentiableAt.prodMk (differentiableAt_const z.2))

theorem complexPairWeightSndSlice_differentiableAt
    (z : Witness.StudentComplexPlane × Witness.StudentComplexPlane) (i : Fin 2) (w : ℂ)
    (hz1 : ‖Witness.studentComplexPlaneImag z.1‖ ≤ 1/7)
    (hw : ‖Witness.studentRealPlaneUpdate (Witness.studentComplexPlaneImag z.2) i w.im‖ ≤ 1/7) :
    DifferentiableAt ℂ (complexPairWeightSndSlice z i) w := by
  have hdiff := complexPairWeight_differentiableAt_of_mem_tube (z.1, Function.update z.2 i w)
    (by exact ⟨hz1, by simpa only [Witness.studentComplexPlaneImag_update] using hw⟩)
  exact hdiff.comp w ((differentiableAt_const z.1).prodMk (differentiable_update z.2 i).differentiableAt)

/-- Actual scalar Student decay of the first-plane slice throughout its tube. -/
theorem complexPairWeightFstSlice_norm_le
    (z : Witness.StudentComplexPlane × Witness.StudentComplexPlane) (i : Fin 2) (x y : ℝ)
    (hy : ‖Witness.studentRealPlaneUpdate (Witness.studentComplexPlaneImag z.1) i y‖ ≤ 1/7)
    (hz2 : ‖Witness.studentComplexPlaneImag z.2‖ ≤ 1/7) :
    ‖complexPairWeightFstSlice z i ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤
      (fourierTubeConstant*14^p)*(1+x^2)^(-(s*p)) := by
  let u : Witness.StudentComplexPlane := Function.update z.1 i ((x:ℂ)+(y:ℂ)*Complex.I)
  have hu : ‖Witness.studentComplexPlaneImag u‖ ≤ 1/7 := by
    simpa [u, Witness.studentComplexPlaneImag_update] using hy
  have h := complexPairWeight_fst_coordinate_norm_le
    (Witness.studentComplexPlaneReal u, Witness.studentComplexPlaneReal z.2)
    (Witness.studentComplexPlaneImag u, Witness.studentComplexPlaneImag z.2) i hu hz2
  dsimp only [Witness.pairComplexShift] at h
  rw [Witness.complexShift_real_imag, Witness.complexShift_real_imag] at h
  simpa [complexPairWeightFstSlice, Witness.studentComplexPlaneReal, u, neg_mul] using h

theorem complexPairWeightSndSlice_norm_le
    (z : Witness.StudentComplexPlane × Witness.StudentComplexPlane) (i : Fin 2) (x y : ℝ)
    (hz1 : ‖Witness.studentComplexPlaneImag z.1‖ ≤ 1/7)
    (hy : ‖Witness.studentRealPlaneUpdate (Witness.studentComplexPlaneImag z.2) i y‖ ≤ 1/7) :
    ‖complexPairWeightSndSlice z i ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤
      (fourierTubeConstant*14^p)*(1+x^2)^(-(s*p)) := by
  let u : Witness.StudentComplexPlane := Function.update z.2 i ((x:ℂ)+(y:ℂ)*Complex.I)
  have hu : ‖Witness.studentComplexPlaneImag u‖ ≤ 1/7 := by
    simpa [u, Witness.studentComplexPlaneImag_update] using hy
  have h := complexPairWeight_snd_coordinate_norm_le
    (Witness.studentComplexPlaneReal z.1, Witness.studentComplexPlaneReal u)
    (Witness.studentComplexPlaneImag z.1, Witness.studentComplexPlaneImag u) i hz1 hu
  dsimp only [Witness.pairComplexShift] at h
  rw [Witness.complexShift_real_imag, Witness.complexShift_real_imag] at h
  simpa [complexPairWeightSndSlice, Witness.studentComplexPlaneReal, u, neg_mul] using h

/-- The actual first-plane coordinate contour, including the exact Fourier
phase factors. The only assumptions specify the allowed imaginary tube. -/
theorem complexPairWeightFstSlice_fourier_shift
    (z : Witness.StudentComplexPlane × Witness.StudentComplexPlane) (i : Fin 2) (a₀ b₀ ξ : ℝ)
    (hstrip : ∀ y ∈ Set.uIcc a₀ b₀,
      ‖Witness.studentRealPlaneUpdate (Witness.studentComplexPlaneImag z.1) i y‖ ≤ 1/7)
    (hz2 : ‖Witness.studentComplexPlaneImag z.2‖ ≤ 1/7) :
    (Real.exp (2*Real.pi*ξ*a₀):ℂ) *
      (∫ x : ℝ, complexPairWeightFstSlice z i ((x:ℂ)+(a₀:ℂ)*Complex.I)*
        FourierContour.fourierKernel ξ (x:ℂ)) =
    (Real.exp (2*Real.pi*ξ*b₀):ℂ) *
      (∫ x : ℝ, complexPairWeightFstSlice z i ((x:ℂ)+(b₀:ℂ)*Complex.I)*
        FourierContour.fourierKernel ξ (x:ℂ)) := by
  have hq : (0:ℝ) ≤ (fourierTubeLoss:ℝ) := by exact_mod_cast fourierTubeLoss_nonneg
  apply FourierContour.integral_fourier_shift_eq (complexPairWeightFstSlice z i)
    a₀ b₀ (fourierTubeConstant*14^p) (s*p) ξ
    (by unfold fourierTubeConstant; positivity)
    (by linarith [exponent_student_integrable])
  · intro w hw
    exact complexPairWeightFstSlice_differentiableAt z i w (hstrip w.im hw) hz2
  · intro x y hy
    exact complexPairWeightFstSlice_norm_le z i x y (hstrip y hy) hz2

theorem complexPairWeightSndSlice_fourier_shift
    (z : Witness.StudentComplexPlane × Witness.StudentComplexPlane) (i : Fin 2) (a₀ b₀ ξ : ℝ)
    (hz1 : ‖Witness.studentComplexPlaneImag z.1‖ ≤ 1/7)
    (hstrip : ∀ y ∈ Set.uIcc a₀ b₀,
      ‖Witness.studentRealPlaneUpdate (Witness.studentComplexPlaneImag z.2) i y‖ ≤ 1/7) :
    (Real.exp (2*Real.pi*ξ*a₀):ℂ) *
      (∫ x : ℝ, complexPairWeightSndSlice z i ((x:ℂ)+(a₀:ℂ)*Complex.I)*
        FourierContour.fourierKernel ξ (x:ℂ)) =
    (Real.exp (2*Real.pi*ξ*b₀):ℂ) *
      (∫ x : ℝ, complexPairWeightSndSlice z i ((x:ℂ)+(b₀:ℂ)*Complex.I)*
        FourierContour.fourierKernel ξ (x:ℂ)) := by
  have hq : (0:ℝ) ≤ (fourierTubeLoss:ℝ) := by exact_mod_cast fourierTubeLoss_nonneg
  apply FourierContour.integral_fourier_shift_eq (complexPairWeightSndSlice z i)
    a₀ b₀ (fourierTubeConstant*14^p) (s*p) ξ
    (by unfold fourierTubeConstant; positivity)
    (by linarith [exponent_student_integrable])
  · intro w hw
    exact complexPairWeightSndSlice_differentiableAt z i w hz1 (hstrip w.im hw)
  · intro x y hy
    exact complexPairWeightSndSlice_norm_le z i x y hz1 (hstrip y hy)

end UnitDistance.BinaryTower.ProfileSix.Witness
