-- Specialized from UnitDistance.MixedTower.Geometry.WitnessFourierConstants (see lean/NOTICE).
-- Adapted from UnitDistance.Sqrt241.Geometry.WitnessFourierConstants (see lean/NOTICE).
module

public import UnitDistance.WitnessFourierConstants
public import UnitDistance.BinaryTower.Constants
public import UnitDistance.StudentFourierRegularization
public import UnitDistance.BinaryTower.ProfileSix.Geometry.GaussianProfiles
public import Mathlib.Analysis.Real.Pi.Bounds
public import UnitDistance.BinaryTower.ProfileSix.Geometry.StudentComplexMajorant
public import UnitDistance.BinaryTower.RelativePoly
public import UnitDistance.BinaryTower.RelativeTube
public import UnitDistance.BinaryTower.ProfileSix.Geometry.StudentFourierDirection
public import UnitDistance.BinaryTower.ProfileSix.Geometry.StudentFourierEnvelope
public import UnitDistance.BinaryTower.ProfileSix.Geometry.StudentProfiles
public import UnitDistance.BinaryTower.ProfileSix.Target
public import UnitDistance.BinaryTower.ProfileSix.Witness

@[expose] public section
set_option backward.privateInPublic true

/-! Copy of `UnitDistance.WitnessFourierConstants` for the witness `UnitDistance.BinaryTower.ProfileSix.Witness`:
only its witness-dependent declarations, moved to `UnitDistance.BinaryTower.ProfileSix`;
generic declarations are used from the original. -/
set_option autoImplicit false


/-!
# Uniform Fourier constants for the actual archimedean witness

The constants are certified from the original exact parameters. One complex
Gaussian coordinate costs a factor two; a two-coordinate Student block costs
at most four. Both estimates have exponential rate 105 in the sum of the
ordinary complex-coordinate norms.
-/

open MeasureTheory FourierTransform

namespace UnitDistance.BinaryTower.ProfileSix.Witness

/-- The certified Student tube gives a Fourier rate at least 105. -/
theorem rate_le_studentFourierSigma : 105 ≤ studentFourierSigma := by
  have ha := witness_basic.2.1
  have hs : Real.sqrt a ≤ (1/122 : ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · norm_num
    · norm_num [a]
  unfold studentFourierSigma
  apply (le_div_iff₀ (Real.sqrt_pos.mpr ha)).mpr
  nlinarith [Real.pi_gt_d2]

/-- A small rational enlargement of the certified tube loss gives the
uniform per-pair factor four, with no numerical hypotheses. -/
theorem fourierTubeConstant_le_four : fourierTubeConstant ≤ 4 := by
  have hq0 : (0 : ℝ) ≤ (fourierTubeLoss : ℝ) := by
    exact_mod_cast fourierTubeLoss_nonneg
  have hq : (fourierTubeLoss : ℝ) ≤ 3/5 := by
    have h := (Rat.cast_le (K := ℝ)).mpr fourierTubeLoss_lt.le
    norm_num at h ⊢
    exact h
  have hp : p ≤ 2 := by norm_num [p, increment]
  have he : (-5 : ℝ) ≤ -2*s*p := by norm_num [s, p, increment]
  have hden : (1-(1/7:ℝ)^2)^(-2*s*p) ≤ 3/2 := by
    calc
      _ ≤ (1-(1/7:ℝ)^2)^(-5:ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) he
      _ = ((1-(1/7:ℝ)^2)^5)⁻¹ := by
        norm_num [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 1-(1/7:ℝ)^2)]
      _ ≤ 3/2 := by norm_num
  have hpoly : (1+(fourierTubeLoss:ℝ))^p ≤ 8/3 := by
    calc
      _ ≤ (1+(fourierTubeLoss:ℝ))^(2:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hp
      _ = (1+(fourierTubeLoss:ℝ))^2 := Real.rpow_natCast _ 2
      _ ≤ (1+(3/5:ℝ))^2 := by gcongr
      _ ≤ 8/3 := by norm_num
  unfold fourierTubeConstant
  exact (mul_le_mul hden hpoly (Real.rpow_nonneg (by linarith) _) (by norm_num)).trans
    (by norm_num)

/-- The actual Student power has a dimension-uniform rate-105 envelope. -/
theorem pairProfile_fourier_envelope_rate (ξ : WithLp 2 (ℂ × ℂ)) :
    ‖𝓕 (fun x : WithLp 2 (ℂ × ℂ) => ((pairProfile (WithLp.ofLp x)^p:ℝ):ℂ)) ξ‖ ≤
      (4*pairMass)*Real.exp (-105*(‖(WithLp.ofLp ξ).1‖+‖(WithLp.ofLp ξ).2‖)) := by
  refine (pairProfile_fourier_envelope ξ).trans ?_
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_right fourierTubeConstant_le_four pairMass_pos.le
  · apply Real.exp_le_exp.mpr
    nlinarith [rate_le_studentFourierSigma,
      norm_nonneg (WithLp.ofLp ξ).1, norm_nonneg (WithLp.ofLp ξ).2]
  · positivity
  · positivity [pairMass_pos]

/-- Exact Fourier transform of the compact-place p-th power. -/
theorem compactProfile_fourier_eq (ξ : ℂ) :
    𝓕 (fun z : ℂ => ((compactProfile z^p:ℝ):ℂ)) ξ =
      ((compactMass * Real.exp (-Real.pi^2*‖ξ‖^2/(2*compactDelta*p)) : ℝ) : ℂ) := by
  have hpos : 0 < 2*compactDelta*p := by positivity [compactDelta_pos, witness_basic.2.2.1]
  have h := fourier_gaussian_innerProductSpace (V := ℂ)
    (b := ((2*compactDelta*p:ℝ):ℂ)) hpos ξ
  convert! h using 1
  · apply congrArg (fun f : ℂ → ℂ => 𝓕 f ξ)
    funext z
    rw [compactProfile_gaussian, complexGaussian_power]
    simp only [complexGaussian, Complex.ofReal_exp, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_pow]
  · rw [compactMass_eq]
    simp [Complex.finrank_real_complex, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow]

/-- A single ordinary complex Gaussian coordinate has factor two and rate 105. -/
theorem compactProfile_fourier_envelope_rate (ξ : ℂ) :
    ‖𝓕 (fun z : ℂ => ((compactProfile z^p:ℝ):ℂ)) ξ‖ ≤
      (2*compactMass)*Real.exp (-105*‖ξ‖) := by
  have hb : 0 < 2*compactDelta*p := by positivity [compactDelta_pos, witness_basic.2.2.1]
  have hb1 : 2*compactDelta*p ≤ 1/500 := by norm_num [p, increment, compactDelta]
  have hpi : 9 ≤ Real.pi^2 := by nlinarith [Real.pi_gt_d2]
  have hq : 4500 ≤ Real.pi^2/(2*compactDelta*p) := (le_div_iff₀ hb).mpr (by linarith)
  have hexp : Real.exp (5/8 : ℝ) ≤ 2 := by
    rw [← Real.exp_log (by norm_num : (0:ℝ) < 2),Real.exp_le_exp]
    linarith [UnitDistance.BinaryTower.Analytic.log_two.1]
  have hbound : Real.exp (-Real.pi^2*‖ξ‖^2/(2*compactDelta*p)) ≤
      2*Real.exp (-105*‖ξ‖) := by
    calc
      _ ≤ Real.exp ((5/8:ℝ)-105*‖ξ‖) := by
        apply Real.exp_le_exp.mpr
        have hm := mul_le_mul_of_nonneg_right hq (sq_nonneg ‖ξ‖)
        have hform : -Real.pi^2*‖ξ‖^2/(2*compactDelta*p) =
            -(Real.pi^2/(2*compactDelta*p)*‖ξ‖^2) := by ring
        rw [hform]
        nlinarith [sq_nonneg (9000*‖ξ‖-105)]
      _ = Real.exp (5/8:ℝ)*Real.exp (-105*‖ξ‖) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
  rw [compactProfile_fourier_eq, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (mul_pos compactMass_pos (Real.exp_pos _))]
  nlinarith [mul_le_mul_of_nonneg_left hbound compactMass_pos.le]

/-- The compact p-th power is a temperate multiplier, supplied by its actual
Gaussian Schwartz realization. -/
theorem temperateGrowth_compactProfile_rpow :
    (fun z : ℂ => compactProfile z^p).HasTemperateGrowth := by
  have hpos : 0 < 2*compactDelta*p := by positivity [compactDelta_pos, witness_basic.2.2.1]
  convert (gaussianSchwartz (V := ℂ) (2*compactDelta*p) hpos).hasTemperateGrowth using 1
  funext z
  rw [compactProfile_gaussian, complexGaussian_power]
  rfl

end UnitDistance.BinaryTower.ProfileSix.Witness
