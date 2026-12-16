-- Specialized from UnitDistance.MixedTower.Overlap.GapKernel (see lean/NOTICE).
module

public import UnitDistance.BinaryTower.ProfileDirect.Overlap.Gram
public import UnitDistance.BinaryTower.ProfileDirect.Overlap.Balance

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

noncomputable section
open MeasureTheory Set

namespace UnitDistance.BinaryTower.ProfileDirect.Witness.Overlap

def gap (i k : Fin 4) (h : ℂ) (t : ℝ) :=
  Real.pi / (a * pairOverlapBetaExponent i k) *
    (pairOverlapBetaShiftKernel i k 0 t - pairOverlapBetaShiftKernel i k h t)

theorem integral_gap (i k : Fin 4) (h : ℂ) :
    (∫ t in Ioo (0 : ℝ) 1, gap i k h t) = loss i k h := by
  unfold gap loss
  rw [integral_const_mul,integral_sub (integrableOn_pairOverlapBetaShiftKernel i k 0)
      (integrableOn_pairOverlapBetaShiftKernel i k h),
    pairOverlapCoordinateConvolution_beta_density,pairOverlapCoordinateConvolution_beta_density,
    mul_sub]

theorem gap_nonneg (i k : Fin 4) (h : ℂ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    0 ≤ gap i k h t := by
  have ha := witness_basic.2.1
  have hA := pairOverlapBetaExponent_pos i k
  have hn : 0 ≤ a*t*(1-t)*‖h‖^2 := by positivity [ht.1,sub_pos.mpr ht.2]
  unfold gap pairOverlapBetaShiftKernel
  simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,
    add_zero,Real.one_rpow,mul_one]
  apply mul_nonneg (by positivity)
  rw [← mul_one (pairOverlapBetaDensity i k t),mul_assoc,one_mul,← mul_sub]
  exact mul_nonneg (pairOverlapBetaDensity_nonneg i k ht)
    (one_sub_one_add_rpow_neg_nonneg_le hA.le hn).1

def kernel (i j k l : Fin 4) (u : ℝ) (tv : ℝ × ℝ) :=
  gap i k (Real.exp u) tv.1 * gap j l (Real.exp (-u)) tv.2

theorem integral_slice (i j k l : Fin 4) (u : ℝ) :
    (∫ tv, kernel i j k l u tv ∂pairOverlapBetaSquareMeasure) =
      loss i k (Real.exp u) * loss j l (Real.exp (-u)) := by
  unfold kernel pairOverlapBetaSquareMeasure
  rw [integral_prod_mul,integral_gap,integral_gap]

theorem kernel_eq (i j k l : Fin 4) (u : ℝ) (tv : ℝ × ℝ) :
    kernel i j k l u tv =
      (pairOverlapBetaScale i j k l * (pairOverlapBetaDensity i k tv.1 *
        pairOverlapBetaDensity j l tv.2)) *
      unbalanced (pairOverlapBetaExponent i k) (pairOverlapBetaExponent j l)
        (a*tv.1*(1-tv.1)) (a*tv.2*(1-tv.2)) u := by
  unfold kernel gap pairOverlapBetaShiftKernel pairOverlapBetaScale unbalanced
    pairHyperbolaFirstFactor pairHyperbolaSecondFactor
  rw [norm_complex_exp_sq,norm_complex_exp_sq,show 2*(-u) = -2*u by ring]
  simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,
    add_zero,Real.one_rpow,mul_one]
  ring

variable (i j k l : Fin 4)

theorem in_square : ∀ᵐ tv ∂pairOverlapBetaSquareMeasure,
    tv ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1 := by
  unfold pairOverlapBetaSquareMeasure
  rw [Measure.prod_restrict]
  exact self_mem_ae_restrict (measurableSet_Ioo.prod measurableSet_Ioo)

theorem integral_time (tv : ℝ × ℝ) (ht : tv.1 ∈ Ioo (0:ℝ) 1)
    (hv : tv.2 ∈ Ioo (0:ℝ) 1) :
    (∫ u, kernel i j k l u tv) =
      pairArchScale * pairOverlapBetaNormalizedRemainderKernel i j k l tv := by
  have ha := witness_basic.2.1
  have hX : 0 < a*tv.1*(1-tv.1) := by positivity [ht.1,sub_pos.mpr ht.2]
  have hY : 0 < a*tv.2*(1-tv.2) := by positivity [hv.1,sub_pos.mpr hv.2]
  simp_rw [kernel_eq]
  rw [integral_const_mul,integral_unbalanced hX hY,pairHyperbolaMean_beta ht hv]
  unfold pairArchScale pairOverlapBetaScale pairOverlapBetaNormalizedRemainderKernel
  simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow]
  ring

theorem integrable_kernel :
    Integrable (Function.uncurry (kernel i j k l)) (volume.prod pairOverlapBetaSquareMeasure) := by
  have hm : Measurable (Function.uncurry (kernel i j k l)) := by
    unfold kernel gap pairOverlapBetaShiftKernel pairOverlapBetaDensity
    fun_prop
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [in_square] with tv htv
    change Integrable (fun u => kernel i j k l u tv)
    simp_rw [kernel_eq]
    apply Integrable.const_mul
    apply integrable_unbalanced (pairOverlapBetaExponent_pos i k).le
      (pairOverlapBetaExponent_pos j l).le
    · positivity [witness_basic.2.1,htv.1.1,sub_pos.mpr htv.1.2]
    · positivity [witness_basic.2.1,htv.2.1,sub_pos.mpr htv.2.2]
    · rw [pairHyperbolaMean_beta htv.1 htv.2]
      exact pairOverlap_betaScale_pos_le_one htv.1 htv.2 |>.2
  · apply ((integrable_pairOverlapBetaNormalizedRemainderKernel i j k l).const_mul
      pairArchScale).congr
    filter_upwards [in_square] with tv htv
    rw [← integral_time i j k l tv htv.1 htv.2]
    apply integral_congr_ae
    filter_upwards with u
    exact (Real.norm_of_nonneg (mul_nonneg (gap_nonneg i k (Real.exp u) htv.1)
      (gap_nonneg j l (Real.exp (-u)) htv.2))).symm

def integrand (u : ℝ) := loss i k (Real.exp u) * loss j l (Real.exp (-u))

theorem integrable_integrand : Integrable (integrand i j k l) := by
  apply (integrable_kernel i j k l).integral_prod_left.congr
  exact Filter.Eventually.of_forall (integral_slice i j k l)

theorem integral_integrand :
    (∫ u, integrand i j k l u) = pairArchScale * pairOverlapRemainderMean i j k l := by
  unfold integrand
  simp_rw [← integral_slice]
  rw [integral_integral_swap (integrable_kernel i j k l),pairOverlapRemainderMean,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [in_square] with tv htv
  exact integral_time i j k l tv htv.1 htv.2

end UnitDistance.BinaryTower.ProfileDirect.Witness.Overlap
