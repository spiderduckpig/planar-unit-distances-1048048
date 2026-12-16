-- Specialized from UnitDistance.MixedTower.Geometry.StudentComplexRoots (see lean/NOTICE).
module

public import UnitDistance.BinaryTower.RelativeTube
public import UnitDistance.StudentComplexExtension
public import Mathlib.Analysis.Complex.SqrtDeriv

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 600000

/-!
# Square-root coordinates in the Student tube

The displacement of the reciprocal first has a *relative* bound.
The positive real part of the principal square root then controls the
second factor in a difference of squares, even far out in the tail.
-/

namespace UnitDistance.BinaryTower.ProfileSix.Witness
open BernsteinTube

theorem root_coordinate_bounds (x : Witness.StudentRealPlane) :
    0 ≤ Real.sqrt ((1+‖x‖^2)⁻¹) ∧ Real.sqrt ((1+‖x‖^2)⁻¹) ≤ 1 := by
  refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr ?_⟩
  exact (inv_le_one₀ (by positivity)).mpr (by nlinarith [sq_nonneg ‖x‖])

theorem root_of_real {t : ℝ} (ht : 0 ≤ t) :
    Complex.sqrt (t:ℂ) = (Real.sqrt t:ℂ) := by
  rw [Complex.sqrt,← Complex.ofReal_ofNat,← Complex.ofReal_inv,← Complex.ofReal_cpow ht,
    Real.sqrt_eq_rpow,one_div]

private theorem root_bound {w : ℂ} {t b : ℝ} (ht : 0 < t) (hb : 0 ≤ b)
    (h : ‖w - (t:ℂ)‖ ≤ b * t) :
    ‖Complex.sqrt w - (Real.sqrt t:ℂ)‖ ≤ b * Real.sqrt t := by
  have hp := Real.sqrt_pos.mpr ht
  have hsq : Complex.sqrt w ^ 2 = w := by
    simpa only [Complex.sqrt,Nat.cast_ofNat] using
      Complex.cpow_nat_inv_pow w (n := 2) (by decide)
  have hr : 0 ≤ (Complex.sqrt w).re := by
    rw [Complex.sqrt,Complex.cpow_inv_two_re]
    exact Real.sqrt_nonneg _
  have hl : Real.sqrt t ≤ ‖Complex.sqrt w + (Real.sqrt t:ℂ)‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    rw [Complex.add_re,Complex.ofReal_re]
    exact le_add_of_nonneg_left hr
  apply le_of_mul_le_mul_right _ hp
  calc
    _ ≤ ‖Complex.sqrt w - (Real.sqrt t:ℂ)‖ * ‖Complex.sqrt w + (Real.sqrt t:ℂ)‖ :=
      mul_le_mul_of_nonneg_left hl (norm_nonneg _)
    _ = ‖w - (t:ℂ)‖ := by
      rw [← norm_mul,mul_comm,← sq_sub_sq,hsq,← Complex.ofReal_pow,Real.sq_sqrt ht.le]
    _ ≤ b * t := h
    _ = b * Real.sqrt t * Real.sqrt t := by rw [mul_assoc,Real.mul_self_sqrt ht.le]

theorem root_displacement_le (x y : Witness.StudentRealPlane) (hy : ‖y‖ ≤ 1/7) :
    ‖Complex.sqrt (studentDenominator (complexShift x y))⁻¹ -
      ((Real.sqrt ((1+‖x‖^2)⁻¹):ℝ):ℂ)‖ ≤ (fourierTubeOmega:ℝ) * Real.sqrt ((1+‖x‖^2)⁻¹) := by
  let A : ℝ := 1+‖x‖^2
  let D : ℂ := studentDenominator (complexShift x y)
  have hA : 0 < A := by dsimp [A]; positivity
  have hDre : 0 < D.re := studentDenominator_re_pos x y (by norm_num) (by norm_num) hy
  have hD : D ≠ 0 := by intro hz; simp [hz] at hDre
  have hAc : (A:ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  rw [fourierTubeOmega_eq]
  apply root_bound (inv_pos.mpr hA) (by norm_num)
  have hnum : ‖D - (A:ℂ)‖ ≤ (↑(1/6:ℚ) : ℝ) * ‖D‖ := by
    dsimp [D,A]
    have hl := studentDenominator_norm_lower x y (by norm_num : (0:ℝ) ≤ 1/7) hy
    apply (studentDenominator_sub_real_norm_le x y).trans
    push_cast
    nlinarith [sq_nonneg (‖x‖-1),norm_nonneg y,
      mul_le_mul_of_nonneg_left hy (norm_nonneg x)]
  change ‖D⁻¹ - ((A⁻¹:ℝ):ℂ)‖ ≤ _ * A⁻¹
  rw [Complex.ofReal_inv,inv_sub_inv hD hAc,norm_div,norm_mul,norm_sub_rev,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hA,div_mul_eq_div_div,div_eq_mul_inv _ A]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (norm_pos_iff.mpr hD)).mpr hnum)
    (inv_pos.mpr hA).le

end UnitDistance.BinaryTower.ProfileSix.Witness
