module

public import UnitDistance.Octic.Critical.Weights

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000

/-!
# Regrouping the Gaussian prime side in the explicit formula

The series over the actual prime ideals of K is summed first over
powers, then over absolute norms. The regrouping follows the argument
of UnitDistance.TsfasmanVladutPrimeRegroup.
-/

noncomputable section
open NumberField IsDedekindDomain MeasureTheory Set Filter Topology
namespace UnitDistance.Octic.Critical
open NumberFieldAnalysis

theorem prime_term (e a : ℝ) {q : ℝ} (hq : 1 < q) (m : ℕ) :
    ((Real.log q*q^(-(((m+1:ℕ):ℝ)*(1+a))) : ℝ) : ℂ) *
      tilt e (1/2+a) (((m+1:ℕ):ℝ)*Real.log q) =
        ((Real.log q * term e q m : ℝ) : ℂ) := by
  have hq0 : 0 < q := by linarith
  have hp : q^(-(((m+1:ℕ):ℝ)*(1+a))) *
      Real.exp ((1/2+a)*(((m+1:ℕ):ℝ)*Real.log q)) = ((Real.sqrt q)⁻¹)^(m+1) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_neg hq0.le,← Real.rpow_mul_natCast hq0.le,
      Real.rpow_def_of_pos hq0,Real.rpow_def_of_pos hq0,← Real.exp_add]
    congr 1
    ring
  rw [term,← hp,tilt,kernel]
  push_cast
  ring

variable (K : Type*) [Field K] [NumberField K]

theorem hasSum_prime (e a : ℝ) (he : 0 < e) (ha : 0 < a) :
    HasSum (fun q : ℕ => (primeNormCount K (q+2) : ℝ)*weight e (q+2))
      (DedekindResidue.primeSideH K a (kernel e) 0).re := by
  let f : tvPrimePowerIndex K → ℂ := fun pk =>
    (tvPrimeSideWeight K a pk : ℂ) * tilt e (1/2+a) (0+tvPrimeSideShift K pk)
  have hs : Summable f := summable_weighted_translate (shift := tvPrimeSideShift K)
    (tvPrimeSideWeight_nonneg K a) (summable_tvPrimeSideWeight K ha) (tilt_le he _) 0
  have hpower : ∀ P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥},
      (∑' m : ℕ, f (P,m)) = (weight e (Ideal.absNorm P.1) : ℂ) := by
    intro P
    have hq : 1 < (Ideal.absNorm P.1 : ℝ) := by
      exact_mod_cast primeIdeal_absNorm_gt_one K ((tvPrimeIdealEquiv K) P)
    have h := Complex.hasSum_ofReal.mpr
      ((summable_terms he.le hq).hasSum.mul_left (Real.log (Ideal.absNorm P.1)))
    refine (tsum_congr ?_).trans h.tsum_eq
    intro m
    simpa only [f,tvPrimeSideWeight,tvPrimeSideShift,zero_add,neg_mul] using
      prime_term e a hq m
  have hp : HasSum (fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} =>
      (weight e (Ideal.absNorm P.1) : ℂ))
      (DedekindResidue.primeSideH K a (kernel e) 0) := by
    have h := hs.prod.hasSum
    rw [← hs.tsum_prod] at h
    have hfun := funext hpower
    rw [hfun] at h
    exact h
  have hreal : HasSum (fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} =>
      weight e (Ideal.absNorm P.1))
      (DedekindResidue.primeSideH K a (kernel e) 0).re := by
    simpa only [Complex.ofReal_re] using Complex.hasSum_re hp
  have hheight : HasSum (fun P : HeightOneSpectrum (𝓞 K) =>
      weight e (Ideal.absNorm P.asIdeal))
      (DedekindResidue.primeSideH K a (kernel e) 0).re :=
    (tvPrimeIdealEquiv K).hasSum_iff.mp hreal
  simpa only [Nat.cast_add, Nat.cast_ofNat] using
    tv_primeNormCount_hasSum_shift K (weight := fun q : ℕ => weight e q) hheight

theorem field_bound (hz : OnLine K) (hcomplex : InfinitePlace.nrRealPlaces K = 0)
    {e : ℝ} (he : 0 < e) (J : Finset ℕ) :
    2*(∑ q ∈ J, (primeNormCount K (q+2) : ℝ)*weight e (q+2)) ≤
      Real.log (absoluteDiscriminant K) + (Module.finrank ℚ K : ℝ)*
        (-(Real.eulerMascheroniConstant+Real.log (8*Real.pi)) +
          ∫ y in Ioi (0:ℝ), arch e y) + pole e := by
  have h := primeSide_bound K hz hcomplex he (by norm_num : (0:ℝ)<1/4) le_rfl
  have hs := hasSum_prime K e (1/4) he (by norm_num)
  rw [← hs.tsum_eq] at h
  simp only [absoluteDiscriminant_eq_abs] at h ⊢
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ)≤2)) h
  apply Summable.sum_le_tsum J _ hs.summable
  exact fun q _ => mul_nonneg (Nat.cast_nonneg _) (weight_nonneg e
    (by linarith [Nat.cast_nonneg (α := ℝ) q]))

end UnitDistance.Octic.Critical
