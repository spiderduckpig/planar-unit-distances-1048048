module

public import UnitDistance.DeformedIdealPullback
public import UnitDistance.BinaryTower.MarginDirect

@[expose] public section
set_option backward.privateInPublic true
set_option autoImplicit false

/-!
# Packing with the actual envelope constant

For M ≥ 2 the geometric ratio is at most half the numerator in
the bound for the nonzero terms. It suffices to bound that numerator
by 2/3, even in dimension one.
-/
namespace UnitDistance.Packing

theorem coefficientRatio_bounds_direct (d : ℕ) (hd : 1 ≤ d) (M μ σ : ℝ) (hM : 2 ≤ M)
    (hgap : Real.log M + 2*Real.log 5 + 407/1000 ≤ σ*μ) :
    coefficientRatio d μ σ < 1 ∧
      M^d * coefficientRatio d μ σ/(1-coefficientRatio d μ σ) < 1 := by
  have hMp : 0 < M := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) hM
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hMpow : (2:ℝ) ≤ M^d := by
    calc
      _ ≤ M := hM
      _ = M^1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ M) hd
  have hqpos := coefficientRatio_pos d μ σ
  have hid : M^d * coefficientRatio d μ σ =
      Real.exp ((d:ℝ)*(Real.log M+2*Real.log 5-σ*μ)) := by
    unfold coefficientRatio
    rw [show M^d = Real.exp ((d:ℝ)*Real.log M) by
      rw [Real.exp_nat_mul, Real.exp_log hMp],
      show (5:ℝ)^(2*d) = Real.exp (((2*d:ℕ):ℝ)*Real.log 5) by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<5)]]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hbound : M^d * coefficientRatio d μ σ ≤ Real.exp (-(407/1000*(d:ℝ))) := by
    rw [hid]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hl : Real.log (3/2) < 407/1000*(d:ℝ) := by
    linarith [BinaryTower.Analytic.D18.log_packing18.2]
  have he := Real.exp_lt_exp.mpr hl
  rw [Real.exp_log (by norm_num : (0:ℝ)<3/2)] at he
  have he' : Real.exp (-(407/1000*(d:ℝ))) < 2/3 := by
    rw [Real.exp_neg]
    exact (inv_lt_comm₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<2/3)).mpr (by norm_num; linarith)
  have hqbound : 2*coefficientRatio d μ σ ≤ M^d * coefficientRatio d μ σ :=
    mul_le_mul_of_nonneg_right hMpow hqpos.le
  have hq : coefficientRatio d μ σ < 1 := by linarith
  refine ⟨hq, ?_⟩
  apply (div_lt_iff₀ (sub_pos.mpr hq)).mpr
  linarith

end UnitDistance.Packing

noncomputable section
open NumberField NumberField.InfinitePlace MeasureTheory Filter
open scoped nonZeroDivisors Classical FourierTransform
namespace UnitDistance.EuclideanIdeal
variable (K : Type*) [Field K] [NumberField K] [IsTotallyComplex K]

theorem deformed_dual_normalized_exponential_sum_lt_direct
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (h : ComplexPlace K → ℝ)
    (hh : ∑ w, h w = 0) {A M σ : ℝ} (hA : 0 < A) (hM : 2 ≤ M) (hσ : 0 ≤ σ)
    (hgap : Real.log M+2*Real.log 5+407/1000 ≤ σ*dualScale K I) :
    Summable (fun w : NonzeroDeformedDual K I h =>
      Real.exp (-σ*coordinateNorm K (w.1 : Space K))) ∧
    (A*M^nrComplexPlaces K)*
      (∑' w : NonzeroDeformedDual K I h, Real.exp (-σ*coordinateNorm K (w.1 : Space K))) < A := by
  have hc : dualPackingRatio K I σ < 1 ∧
      M^nrComplexPlaces K*dualPackingRatio K I σ/(1-dualPackingRatio K I σ) < 1 := by
    simpa only [dualPackingRatio, Packing.coefficientRatio] using
      Packing.coefficientRatio_bounds_direct (nrComplexPlaces K) (complex_places_pos K)
        M (dualScale K I) σ hM hgap
  have hs := deformed_dual_exponential_summable_and_le K I h hh hσ hc.1
  refine ⟨hs.1, ?_⟩
  have hMpos : 0 < M := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) hM
  calc
    _ ≤ (A*M^nrComplexPlaces K)*(dualPackingRatio K I σ/(1-dualPackingRatio K I σ)) :=
      mul_le_mul_of_nonneg_left hs.2 (by positivity)
    _ = A*(M^nrComplexPlaces K*dualPackingRatio K I σ/(1-dualPackingRatio K I σ)) := by ring
    _ < A*1 := mul_lt_mul_of_pos_left hc.2 hA
    _ = A := mul_one _

/-- Every translated finite sum of an actual ideal lattice after any
reciprocal deformation has the paper's factor-two mass/covolume bound.
No actual Fourier-tail or approximation hypothesis is retained. -/
theorem translated_deformed_ideal_sum_le_of_envelope_direct
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (h : ComplexPlace K → ℝ)
    (hh : ∑ w, h w = 0) {f : Space K → ℝ}
    (hf : f.HasTemperateGrowth) (hpos : ∀ x, 0 ≤ f x) (hfi : Integrable f)
    (hA : 0 < ∫ x, f x) {M σ : ℝ} (hM : 2 ≤ M) (hσ : 0 ≤ σ)
    (hgap : Real.log M+2*Real.log 5+407/1000 ≤ σ*dualScale K I)
    (hFourier : ∀ ξ : Space K, ‖𝓕 (fun x => (f x : ℂ)) ξ‖ ≤
      ((∫ x, f x)*M^nrComplexPlaces K)*Real.exp (-σ*coordinateNorm K ξ))
    (r : Space K) (points : Finset (deformedLattice K I h)) :
    ∑ v ∈ points, f (r+(v:Space K)) ≤
      2*(∫ x, f x) / ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
        (2⁻¹)^nrComplexPlaces K*Real.sqrt |(discr K : ℝ)|) := by
  have hs := deformed_dual_normalized_exponential_sum_lt_direct K I h hh hA hM hσ hgap
  have hMpos : 0 < M := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) hM
  have hb := translated_gaussian_limit_sum_le_of_envelope (deformedLattice K I h)
    (coordinateSeminorm K) (coordinateSeminorm_le K) hf hpos hfi
    (by positivity : 0 ≤ (∫ x, f x)*M^nrComplexPlaces K) hσ
    (by simpa only [coordinateSeminorm_apply] using hFourier)
    (by simpa only [coordinateSeminorm_apply] using hs.1)
    (by simpa only [coordinateSeminorm_apply] using hs.2) r points
  rwa [covolume_deformedLattice K I h hh, covolume_lattice K I] at hb

theorem translated_pulledBack_ideal_sum_le_of_envelope_direct
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (h : ComplexPlace K → ℝ)
    (hh : ∑ w, h w = 0) {f : Space K → ℝ}
    (hf : f.HasTemperateGrowth) (hpos : ∀ x, 0 ≤ f x) (hfi : Integrable f)
    (hA : 0 < ∫ x, f x) {M σ : ℝ} (hM : 2 ≤ M) (hσ : 0 ≤ σ)
    (hgap : Real.log M+2*Real.log 5+407/1000 ≤ σ*dualScale K I)
    (hFourier : ∀ ξ : Space K, ‖𝓕 (fun x => (f x : ℂ)) ξ‖ ≤
      ((∫ x, f x)*M^nrComplexPlaces K)*Real.exp (-σ*coordinateNorm K ξ))
    (r : Space K) (points : Finset (lattice K I)) :
    ∑ v ∈ points, f (deformation K h (r+(v:Space K))) ≤
      2*(∫ x, f x) / ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
        (2⁻¹)^nrComplexPlaces K*Real.sqrt |(discr K : ℝ)|) := by
  have hb := translated_deformed_ideal_sum_le_of_envelope_direct K I h hh hf hpos hfi hA
    hM hσ hgap hFourier (deformation K h r)
    (points.map (latticeDeformation K I h).toEquiv.toEmbedding)
  simp only [Finset.sum_map] at hb
  change (∑ v ∈ points, f (deformation K h r+deformation K h (v:Space K))) ≤ _ at hb
  simpa only [map_add] using hb

end UnitDistance.EuclideanIdeal
