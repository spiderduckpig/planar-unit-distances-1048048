module

public import UnitDistance.RelativeHeckeEntireComparison
public import UnitDistance.Octic.Critical.Weil
public import UnitDistance.BinaryTower.Increment

@[expose] public section

/-!
# Uniform estimate for the absolute completed zeta functions

Use the ordinary divisor of a single completed Dedekind zeta function.
No cancellation between the zeros of two fields is required.
The divisor argument follows UnitDistance.RelativeZeroDivisor.
-/
namespace UnitDistance.BinaryTower.Increment
open Filter Set Complex NumberField DedekindResidue
open UnitDistance.NumberFieldAnalysis UnitDistance.HeckeAnalysis
open UnitDistance.EntireDivisor OverflowResidueRH Octic.Critical
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

variable (K : Type) [Field K] [NumberField K]

def centered : EntireEvenFunction where
  toFun := centeredRelativeFactor (completedDedekindZetaEntire K)
  differentiable := centeredRelativeFactor_differentiable (differentiable_completedDedekindZetaEntire K)
  nontrivial := by
    refine ⟨1/2, ?_⟩
    norm_num [centeredRelativeFactor]
    exact completedDedekindEntire_one_ne_zero K
  even := by
    intro z
    unfold centeredRelativeFactor
    rw [show -z+1/2 = 1-(z+1/2) by ring,completedDedekindEntire_one_sub]

def toZero (z : NonzeroZero (centered K)) : ZetaZeros K :=
  ⟨z.1+1/2, (zetaZeroDivisor_ne_zero_iff K).mpr z.2.1⟩

theorem injective : Function.Injective (toZero K) := by
  intro z w h
  apply Subtype.ext
  exact add_right_cancel (congrArg Subtype.val h)

theorem point_weights :
    Summable (fun z : NonzeroZero (centered K) =>
      (analyticOrderNatAt (centered K).toFun z.1 : ℝ)/(1+z.1.im^2)) := by
  have hs := (summable_zetaZeros_inv_sq K 1 (by norm_num)).comp_injective (injective K)
  have hh : Summable (fun z : NonzeroZero (centered K) =>
      (zetaZeroDivisor K (z.1+1/2) : ℝ)/(1+z.1.im^2)) := by
    simpa [Function.comp_def,toZero] using hs
  simpa only [zetaZeroDivisor_eq_natOrder,Int.cast_natCast,centered,analyticOrderNatAt,
    centeredRelativeFactor_analyticOrder] using hh

theorem inv_sq : HadamardZeroInvSqSummability (ZeroOccurrenceLoc (centered K)) := by
  apply HadamardZeroInvSqSummability.of_invSqSummable_normProper
    (ZeroOccurrenceLoc_ne_zero _) _ (ZeroOccurrenceNormProper _)
  apply summable_inv_sq_of_im_weight (ZeroOccurrenceNormProper _)
  change Summable (fun i : (Σ z : NonzeroZero (centered K),
      Fin (analyticOrderNatAt (centered K).toFun z.1)) => 1/(1+i.1.1.im^2))
  apply (summable_sigma_of_nonneg (fun i => by positivity)).mpr
  refine ⟨fun _ => summable_of_hasFiniteSupport (Set.toFinite _), ?_⟩
  simpa [tsum_fintype,nsmul_eq_mul,div_eq_mul_inv] using point_weights K

theorem line (hz : OnLine K) (i : ZeroOccurrence (centered K)) :
    (ZeroOccurrenceLoc (centered K) i).re = 0 := by
  have h := hz (ZeroOccurrenceLoc (centered K) i + 1/2)
    (ZeroOccurrenceLoc_is_zero (centered K) i)
  simp at h
  exact h

def size (t : ℝ) := ‖(centered K).toFun t‖

theorem size_pos (hz : OnLine K) {t : ℝ} (ht : 0 < t) : 0 < size K t := by
  apply norm_pos_iff.mpr
  intro h
  have he := hz (t+1/2) h
  simp at he
  exact ht.ne' he

theorem estimate (hz : OnLine K) {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1/4) :
    Good (size K) ε ∧ size K (1/2) ≤ size K (1/2+ε) := by
  let E := centered K
  let P := ZeroOccurrenceNegationPairingData E
  have hg := subquadraticLogNormGrowth_translate
    (completedDedekindZetaEntire_subquadratic_log_norm_growth K) (1/2 : ℂ)
  have hi := inv_sq K
  obtain ⟨A,B,hfactor⟩ := exists_exp_affine_canonical_product E.differentiable hi
    (ZeroOccurrenceNormProper E) (OriginMultiplicity E) (analyticOrderAt_eq_canonical_divisor E) hg
  have hB := exp_affine_canonical_product_slope_re_zero hi P (OriginMultiplicity E)
    E.even (le_refl (0:ℝ)) (fun i => by rw [line K hz,abs_zero]) hfactor
  let F (J : Finset P.half) := pairedPartialProduct P.repLoc (OriginMultiplicity E) (Real.exp A.re) J
  have hl (t : ℝ) (ht : 0 < t) :
      Tendsto (fun J => F J t) atTop (𝓝 (size K t)) :=
    pairedPartialProduct_tendsto_norm_of_factorization hi P _ hB hfactor ht.le
  have hlog (t : ℝ) (ht : 0 < t) :
      Tendsto (fun J => Real.log (F J t)) atTop (𝓝 (Real.log (size K t))) :=
    (hl t ht).log (size_pos K hz ht).ne'
  have ha : (0:ℝ)<1/2 := by norm_num
  have hb : 0<1/2+ε := by positivity
  have hc : (0:ℝ)<3/2 := by norm_num
  have hrep (j : P.half) : (P.repLoc j).re = 0 := line K hz (P.pairEquiv (j,false))
  refine ⟨⟨size_pos K hz ha,size_pos K hz hb,size_pos K hz hc,?_⟩,?_⟩
  · apply le_of_tendsto_of_tendsto ((hlog _ hb).sub (hlog _ ha))
      (((hlog _ hc).sub (hlog _ hb)).const_mul (12*ε))
    exact .of_forall fun J => (good_product hε he P.repLoc (OriginMultiplicity E)
      (Real.exp_pos A.re) hrep (fun j => hi.zero_ne (P.pairEquiv (j,false))) J).2.2.2
  · apply le_of_tendsto_of_tendsto (hl _ ha) (hl _ hb)
    refine .of_forall fun J => pairedPartialProduct_mono P.repLoc _ (le_refl 0)
      (Real.exp_nonneg _) (fun i => by rw [hrep,abs_zero]) J ha.le hb.le (by linarith)

end
end UnitDistance.BinaryTower.Increment
