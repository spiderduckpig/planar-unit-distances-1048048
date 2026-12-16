module

public import UnitDistance.Octic.Critical.Transform

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-!
# The Gaussian explicit formula under the critical-line condition

Adapted from UnitDistance.TsfasmanVladutWeil. Positivity is needed only
at the actual zeros of the completed Dedekind zeta function. We retain
the two pole terms as a constant independent of the field.
-/

noncomputable section
open MeasureTheory Set Filter Topology NumberField
open scoped NNReal ENNReal
namespace UnitDistance.Octic.Critical
open NumberFieldAnalysis

theorem boundary {e σ : ℝ} (he : 0 < e)
    (hσ : 0 < σ) (hσl : -1 ≤ σ) (hσr : σ ≤ 2)
    (l : Filter ℝ) (habs : Tendsto (fun t : ℝ => |t|) l atTop) :
    Tendsto (fun t : ℝ => DedekindResidue.rhoFT
      (fun x => ((DedekindResidue.poitouKernel σ x : ℝ) : ℂ)) t *
      DedekindResidue.gammaFT (kernel e) t) l (𝓝 0) := by
  exact DedekindResidue.tendsto_rhoFT_mul_gammaFT_of_decay hσ hσl hσr
    (DedekindResidue.norm_gammaFT_le_of_fourier_decay (kernel_integrable he)
      (kernel_div he) (le_refl (1:ℝ)) (fourier he)) l habs

theorem boundary_half {e σ : ℝ} (he : 0 < e)
    (hσ : 0 < σ) (hσl : -1 ≤ σ) (hσr : σ ≤ 2)
    (l : Filter ℝ) (habs : Tendsto (fun t : ℝ => |t|) l atTop) :
    Tendsto (fun t : ℝ => DedekindResidue.rhoFT
      (fun x => ((DedekindResidue.poitouKernel σ x : ℝ) : ℂ)) t *
      DedekindResidue.gammaFT (fun x : ℝ => kernel e (x/2)/2) t) l (𝓝 0) := by
  have hFdiv : IntegrableOn (fun x : ℝ =>
      ((fun x : ℝ => kernel e (x/2)/2) 0 - (fun x : ℝ => kernel e (x/2)/2) x)/(x:ℂ))
      (Ioc (-1) 1) := by
    simpa only [zero_div] using DedekindResidue.integrableOn_halfScale_div
      (kernel_div he)
  exact DedekindResidue.tendsto_rhoFT_mul_gammaFT_of_decay hσ hσl hσr
    (DedekindResidue.norm_gammaFT_le_of_fourier_decay
      (DedekindResidue.integrable_halfScale (kernel_integrable he)) hFdiv (le_refl (1:ℝ)) (half_fourier he)) l habs


variable (K : Type*) [Field K] [NumberField K]

def OnLine : Prop := ∀ s : ℂ, DedekindResidue.completedDedekindZetaEntire K s = 0 →
  s.re = 1/2

theorem primeSide_lip {e a : ℝ} (he : 0 < e) (ha : 0 < a) :
    LipschitzWith (lip e (1/2+a) *
      ⟨∑' pk, tvPrimeSideWeight K a pk, tsum_nonneg (tvPrimeSideWeight_nonneg K a)⟩)
      (DedekindResidue.primeSideH K a (kernel e)) := by
  change LipschitzWith _ (fun u => ∑' pk : tvPrimePowerIndex K,
    (tvPrimeSideWeight K a pk : ℂ) * tilt e (1/2+a) (u+tvPrimeSideShift K pk))
  exact lipschitzWith_tsum_weighted_translate
    (w := tvPrimeSideWeight K a) (shift := tvPrimeSideShift K) (G := tilt e (1/2+a))
    (tvPrimeSideWeight_nonneg K a) (summable_tvPrimeSideWeight K ha) (tilt_le he _)
    (tilt_lipschitz he _)

theorem zero_sum (hz : OnLine K) {e : ℝ} (he : 0 < e) (U : Set ℂ) :
    0 ≤ (∑ᶠ ρ, ((MeromorphicOn.divisor (DedekindResidue.completedDedekindZetaEntire K) U ρ : ℤ) : ℂ) *
      DedekindResidue.paperPhi (kernel e) ρ).re := by
  apply re_finsum_nonneg
  intro ρ
  by_cases hρ : MeromorphicOn.divisor (DedekindResidue.completedDedekindZetaEntire K) U ρ = 0
  · simp [hρ]
  have hzero := DedekindResidue.completedDedekindZetaEntire_eq_zero_of_divisor_ne_zero K hρ
  have hdiv : 0 ≤ MeromorphicOn.divisor (DedekindResidue.completedDedekindZetaEntire K) U ρ :=
    (MeromorphicOn.AnalyticOnNhd.divisor_nonneg
      (fun ζ _ => DedekindResidue.analyticAt_completedDedekindZetaEntire K ζ)) ρ
  simp only [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero]
  exact mul_nonneg (by exact_mod_cast hdiv) (re_positive he (hz ρ hzero))


def rhs (e a : ℝ) : ℂ :=
  (DedekindResidue.paperPhi (kernel e) 0 + DedekindResidue.paperPhi (kernel e) 1)
  + ((Real.log |NumberField.discr K| : ℝ) : ℂ)
  + ((-(((InfinitePlace.nrRealPlaces K : ℝ) + 2*(InfinitePlace.nrComplexPlaces K : ℝ)) *
      (Real.eulerMascheroniConstant + Real.log (8*Real.pi)) +
      (InfinitePlace.nrRealPlaces K : ℝ)*(Real.pi/2)) : ℝ) : ℂ)
  + ((InfinitePlace.nrRealPlaces K + 2*InfinitePlace.nrComplexPlaces K : ℕ) : ℂ) *
      (∫ y in Ioi (0:ℝ), ((1/(2*Real.sinh (y/2)) : ℝ) : ℂ)*(1-kernel e y))
  + ((InfinitePlace.nrRealPlaces K : ℕ) : ℂ) *
      (∫ y in Ioi (0:ℝ), ((1/(2*Real.cosh (y/2)) : ℝ) : ℂ)*(1-kernel e y))
  - (DedekindResidue.primeSideH K a (kernel e) 0 +
      DedekindResidue.primeSideH K a (kernel e) 0)

theorem rhs_nonneg (hz : OnLine K) {e a : ℝ} (he : 0 < e) (ha : 0 < a)
    (ha' : a ≤ 1/4) : 0 ≤ (rhs K e a).re := by
  have hF := kernel_integrable he
  have hlip := kernel_lipschitz he
  have hdiv := kernel_div he
  have hdiv2 := kernel_lp he
  have hFa := tilt_integrable he (1/2+a)
  have hGlip := tilt_lipschitz he (1/2+a)
  have hEc := DedekindResidue.locallyBoundedVariationOn_poleWindow_add
    ha (by linarith : 0 < 1+a) hFa hGlip.continuous
  have hΦd : ∀ ζ : ℂ, -a ≤ ζ.re → ζ.re ≤ 1+a →
      DifferentiableAt ℂ (DedekindResidue.paperPhi (kernel e)) ζ := fun z _ _ =>
    differentiable he z
  have hB : ∀ σ t : ℝ, -a ≤ σ → σ ≤ 1+a →
      ‖DedekindResidue.paperPhi (kernel e) ((σ:ℂ)+(t:ℂ)*Complex.I)‖ ≤
        decay e/max |t| 1 := by
    intro σ t h₀ h₁
    refine (strip he σ t (by linarith) (by linarith)).trans ?_
    have hm : 1 ≤ max |t| 1 := le_max_right _ _
    exact div_le_div_of_nonneg_left (decay_pos he).le (by linarith) (by nlinarith)
  have hHc := (primeSide_lip K he ha).continuous
  have hK := primeSide_lip K he ha
  obtain ⟨T, hT, hlim⟩ := DedekindResidue.weil_explicit_formula K ha ha' hF
    ((DedekindResidue.lipschitzWith_complex_re.comp hlip).locallyBoundedVariationOn univ)
    ((DedekindResidue.lipschitzWith_complex_im.comp hlip).locallyBoundedVariationOn univ)
    ((hlip.continuous).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (kernel_neg e) hdiv hdiv2
    (boundary he (by norm_num) (by norm_num) (by norm_num)
      atTop tendsto_abs_atTop_atTop)
    (boundary he (by norm_num) (by norm_num) (by norm_num)
      atBot tendsto_abs_atBot_atTop)
    (boundary_half he (by norm_num) (by norm_num) (by norm_num)
      atTop tendsto_abs_atTop_atTop)
    (boundary_half he (by norm_num) (by norm_num) (by norm_num)
      atBot tendsto_abs_atBot_atTop)
    hΦd hB (DedekindResidue.tendsto_div_max_mul_log_sq (decay e)) hFa
    ((DedekindResidue.lipschitzWith_complex_re.comp hGlip).locallyBoundedVariationOn univ)
    ((DedekindResidue.lipschitzWith_complex_im.comp hGlip).locallyBoundedVariationOn univ)
    (DedekindResidue.lipschitzWith_complex_re.comp_locallyBoundedVariationOn hEc)
    (DedekindResidue.lipschitzWith_complex_im.comp_locallyBoundedVariationOn hEc)
    ((DedekindResidue.lipschitzWith_complex_re.comp hK).locallyBoundedVariationOn univ)
    ((DedekindResidue.lipschitzWith_complex_im.comp hK).locallyBoundedVariationOn univ)
    (hHc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hHc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hlim' : Tendsto (fun n : ℕ => (∑ᶠ ρ,
      ((MeromorphicOn.divisor (DedekindResidue.completedDedekindZetaEntire K)
        (Ioo (-a) (1+a) ×ℂ Ioo (-(T n)) (T n)) ρ : ℤ) : ℂ)*DedekindResidue.paperPhi (kernel e) ρ).re)
      atTop (𝓝 (rhs K e a).re) := by
    simpa only [rhs, kernel_zero, tilt, mul_one, Function.comp_def] using
      Complex.continuous_re.continuousAt.tendsto.comp hlim
  exact ge_of_tendsto hlim' (Eventually.of_forall (fun n => zero_sum K hz he _))


def arch (e x : ℝ) := 1/(2*Real.sinh (x/2))*(1-Real.exp (-e*x^2))

def pole (e : ℝ) := (DedekindResidue.paperPhi (kernel e) 0).re +
  (DedekindResidue.paperPhi (kernel e) 1).re

theorem kernel_arch_integral (e : ℝ) :
    (∫ y in Ioi (0:ℝ), ((1/(2*Real.sinh (y/2)) : ℝ) : ℂ)*(1-kernel e y)) =
      (((∫ y in Ioi (0:ℝ), arch e y) : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  simp only [mem_Ioi] at hy
  simp only [kernel, arch, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_one]

theorem primeSide_bound (hz : OnLine K) (hcomplex : InfinitePlace.nrRealPlaces K = 0)
    {e a : ℝ} (he : 0 < e) (ha : 0 < a) (ha' : a ≤ 1/4) :
    2*(DedekindResidue.primeSideH K a (kernel e) 0).re ≤
      Real.log |NumberField.discr K| + (Module.finrank ℚ K : ℝ)*
        (-(Real.eulerMascheroniConstant+Real.log (8*Real.pi)) +
          ∫ y in Ioi (0:ℝ), arch e y) + pole e := by
  have h := rhs_nonneg K hz he ha ha'
  have hdeg : (2:ℝ)*(InfinitePlace.nrComplexPlaces K : ℝ) = (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast (show 2*InfinitePlace.nrComplexPlaces K = Module.finrank ℚ K by
      simpa only [hcomplex, zero_add] using InfinitePlace.card_add_two_mul_card_eq_rank K)
  rw [rhs, kernel_arch_integral] at h
  simp only [hcomplex, Nat.cast_zero, zero_add, zero_mul, mul_zero, add_zero,
    Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
    Complex.natCast_re, Complex.natCast_im, Complex.ofReal_im,
    sub_zero, Nat.cast_mul, Nat.cast_ofNat] at h
  norm_num at h
  rw [hdeg] at h
  unfold pole
  rw [Real.log_abs]
  convert h using 1 <;> ring

end UnitDistance.Octic.Critical
