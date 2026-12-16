-- Specialized from UnitDistance.MixedTower.Geometry.StudentComplexExtension (see lean/NOTICE).
-- Adapted from UnitDistance.Sqrt241.Geometry.StudentComplexExtension (see lean/NOTICE).
module

public import UnitDistance.StudentComplexExtension
public import UnitDistance.BinaryTower.ProfileSix.Geometry.StudentComplexRoots
public import UnitDistance.BinaryTower.RelativePoly
public import UnitDistance.StudentComplexDenominator
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import UnitDistance.BinaryTower.ProfileSix.Witness

@[expose] public section
set_option backward.privateInPublic true

/-! Copy of `UnitDistance.StudentComplexExtension` for the witness `UnitDistance.BinaryTower.ProfileSix.Witness`:
only its witness-dependent declarations, moved to `UnitDistance.BinaryTower.ProfileSix`;
generic declarations are used from the original. -/
set_option autoImplicit false


/-!
# A genuine holomorphic extension of the polynomial Student weight

The extension uses the principal complex powers of independently defined
quadratic denominators and the actual Bernstein polynomial. Its branch
conditions are proved on the prescribed geometric tube.
-/

open scoped BigOperators

namespace UnitDistance.BinaryTower.ProfileSix.Witness


/-- Complexification in normalized coordinates `x = sqrt(a) z`. The exact
published real exponent `p` is retained, including in the polynomial factor. -/
noncomputable def complexPairWeight (z : Witness.StudentComplexPlane × Witness.StudentComplexPlane) : ℂ :=
  (BernsteinTube.studentDenominator z.1)^((-s*p:ℝ):ℂ) *
  (BernsteinTube.studentDenominator z.2)^((-s*p:ℝ):ℂ) *
  (complexPolynomial (Complex.sqrt (BernsteinTube.studentDenominator z.1)⁻¹)
    (Complex.sqrt (BernsteinTube.studentDenominator z.2)⁻¹))^(p:ℂ)


private theorem denominator_re_pos (x y : Witness.StudentRealPlane) (hy : ‖y‖ ≤ 1/7) :
    0 < (BernsteinTube.studentDenominator (BernsteinTube.complexShift x y)).re :=
  BernsteinTube.studentDenominator_re_pos x y (by norm_num) (by norm_num) hy

private theorem inverse_slit {z : ℂ} (hz : 0 < z.re) : z⁻¹ ∈ Complex.slitPlane := by
  left
  rw [Complex.inv_re]
  exact div_pos hz (Complex.normSq_pos.mpr (by intro h; simp [h] at hz))

/-- The noninteger polynomial power is on its holomorphic principal branch
throughout the actual product of imaginary Euclidean balls. -/
theorem complexPolynomial_denominator_re_pos (x y : Witness.StudentRealPlane × Witness.StudentRealPlane)
    (hy1 : ‖y.1‖ ≤ 1/7) (hy2 : ‖y.2‖ ≤ 1/7) :
    0 < (complexPolynomial
      (Complex.sqrt (BernsteinTube.studentDenominator (Witness.pairComplexShift x y).1)⁻¹)
      (Complex.sqrt (BernsteinTube.studentDenominator (Witness.pairComplexShift x y).2)⁻¹)).re := by
  obtain ⟨hx10, hx11⟩ := root_coordinate_bounds x.1
  obtain ⟨hx20, hx21⟩ := root_coordinate_bounds x.2
  have h := complexPolynomial_re_pos hx10 hx11 hx20 hx21 _ _
    (root_displacement_le x.1 y.1 hy1) (root_displacement_le x.2 y.2 hy2)
  simpa only [Witness.pairComplexShift, add_sub_cancel] using h

private theorem differentiable_studentDenominator :
    Differentiable ℂ (BernsteinTube.studentDenominator (ι:=Fin 2)) := by
  unfold BernsteinTube.studentDenominator
  fun_prop

private theorem differentiable_complexPolynomial :
    Differentiable ℂ (fun z : ℂ × ℂ => complexPolynomial z.1 z.2) := by
  unfold complexPolynomial BernsteinTube.patch BernsteinTube.basis
  fun_prop

/-- Actual complex differentiability at every point of the closed geometric
tube. No assumption of holomorphy or nonvanishing occurs in the statement. -/
theorem complexPairWeight_differentiableAt (x y : Witness.StudentRealPlane × Witness.StudentRealPlane)
    (hy1 : ‖y.1‖ ≤ 1/7) (hy2 : ‖y.2‖ ≤ 1/7) :
    DifferentiableAt ℂ complexPairWeight (Witness.pairComplexShift x y) := by
  have hd1 : DifferentiableAt ℂ (fun z : Witness.StudentComplexPlane × Witness.StudentComplexPlane =>
      BernsteinTube.studentDenominator z.1) (Witness.pairComplexShift x y) :=
    differentiable_studentDenominator.differentiableAt.comp _ differentiableAt_fst
  have hd2 : DifferentiableAt ℂ (fun z : Witness.StudentComplexPlane × Witness.StudentComplexPlane =>
      BernsteinTube.studentDenominator z.2) (Witness.pairComplexShift x y) :=
    differentiable_studentDenominator.differentiableAt.comp _ differentiableAt_snd
  have hre1 := denominator_re_pos x.1 y.1 hy1
  have hre2 := denominator_re_pos x.2 y.2 hy2
  have hne1 : BernsteinTube.studentDenominator (Witness.pairComplexShift x y).1 ≠ 0 := by
    intro hz
    simp only [Witness.pairComplexShift] at hz
    simp [hz] at hre1
  have hne2 : BernsteinTube.studentDenominator (Witness.pairComplexShift x y).2 ≠ 0 := by
    intro hz
    simp only [Witness.pairComplexShift] at hz
    simp [hz] at hre2
  have hpoly := differentiable_complexPolynomial.differentiableAt.comp (Witness.pairComplexShift x y)
    (((Complex.differentiableAt_sqrt (inverse_slit hre1)).comp (Witness.pairComplexShift x y)
        (f := (fun z : Witness.StudentComplexPlane × Witness.StudentComplexPlane =>
          BernsteinTube.studentDenominator z.1)⁻¹) (hd1.inv hne1)).prodMk
      ((Complex.differentiableAt_sqrt (inverse_slit hre2)).comp (Witness.pairComplexShift x y)
        (f := (fun z : Witness.StudentComplexPlane × Witness.StudentComplexPlane =>
          BernsteinTube.studentDenominator z.2)⁻¹) (hd2.inv hne2)))
  exact ((hd1.cpow_const (Or.inl hre1)).mul (hd2.cpow_const (Or.inl hre2))).mul
    (hpoly.cpow_const (Or.inl (complexPolynomial_denominator_re_pos x y hy1 hy2)))

end UnitDistance.BinaryTower.ProfileSix.Witness
