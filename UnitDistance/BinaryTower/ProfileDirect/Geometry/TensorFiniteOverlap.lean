-- Specialized from UnitDistance.MixedTower.Geometry.TensorFiniteOverlap (see lean/NOTICE).
-- Adapted from UnitDistance.Sqrt241.Geometry.TensorFiniteOverlap (see lean/NOTICE).
module

public import UnitDistance.TensorFiniteOverlap
public import UnitDistance.BinaryTower.ProfileDirect.Geometry.TensorFiniteFunctional
public import UnitDistance.LocalOverlapLaw
public import UnitDistance.TensorProfiles
public import UnitDistance.BinaryTower.ProfileDirect.Geometry.Balls
public import UnitDistance.BinaryTower.ProfileDirect.Witness

@[expose] public section
set_option backward.privateInPublic true

/-! Copy of `UnitDistance.TensorFiniteOverlap` for the witness `UnitDistance.BinaryTower.ProfileDirect.Witness`:
only its witness-dependent declarations, moved to `UnitDistance.BinaryTower.ProfileDirect`;
generic declarations are used from the original. -/
set_option autoImplicit false


/-!
# Actual supported finite-place tensor overlap law and moments

All local measures are the actual support-restricted products of valuation
counting measure, unit probability and additive Haar measure. Independence
is proved by factorizing their normalized densities. The common variance
constant allows the full selected census, including width-zero blocks.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal

namespace UnitDistance.BinaryTower.ProfileDirect.Witness

/-- A uniform bound for the magnitude of the logarithmic local shell energy. -/
def finiteShellEnergyBound (v : Place) : ℝ :=
  Local.BallSystem.shellEnergyBound (Finset.range 2 ×ˢ Finset.range 2)
    (shellWeightNat v)

def finiteEnergyVarianceConstant : ℝ := 100000000 * (4 * Real.log 200000000)^2

theorem finiteEnergyVarianceConstant_nonneg : 0 ≤ finiteEnergyVarianceConstant := by
  unfold finiteEnergyVarianceConstant
  positivity

theorem finiteShellEnergyBound_one (v : Place) (hv : v.width = 1) :
    finiteShellEnergyBound v = 0 := by
  simp [finiteShellEnergyBound, Local.BallSystem.shellEnergyBound, shellWeightNat,
    edge, corner, hv, Finset.sum_product, Finset.sum_range_succ]

def VarianceBudget {ι : Type*} [Fintype ι] (v : ι → Place) (d : ℝ) : Prop :=
  (∑ i, finiteShellEnergyBound (v i) ^ 2) ≤ finiteEnergyVarianceConstant * d

private theorem weight_range (v : Place) (hq : v.width = 0 → v.q ≤ 49000000)
    (ij : ℕ × ℕ) :
    shellWeightNat v ij = 0 ∨
      (200000000 : ℝ)⁻¹ ≤ shellWeightNat v ij ∧ shellWeightNat v ij ≤ 1 := by
  have he : edge v = 0 ∨ (200000000 : ℝ)⁻¹ ≤ edge v ∧ edge v ≤ 1 := by
    unfold edge
    split
    · rename_i hw
      have hlo := residueCard_gt_one v
      have hhi : residueCard v ≤ 49000000 := by
        unfold residueCard
        exact_mod_cast hq hw
      have hp := zero_lt_one.trans hlo
      right
      rw [le_div_iff₀ hp,div_le_iff₀ hp]
      constructor <;> linarith
    · split <;> norm_num
  have hb : corner v = 0 ∨ (200000000 : ℝ)⁻¹ ≤ corner v ∧ corner v ≤ 1 := by
    unfold corner
    split <;> norm_num
  unfold shellWeightNat
  split_ifs <;> first | exact he | exact hb | norm_num

theorem finiteShellEnergyBound_le (v : Place) (hq : v.width = 0 → v.q ≤ 49000000) :
    finiteShellEnergyBound v ≤ 4 * Real.log 200000000 := by
  unfold finiteShellEnergyBound Local.BallSystem.shellEnergyBound
  calc
    _ ≤ ∑ _ij ∈ Finset.range 2 ×ˢ Finset.range 2, Real.log 200000000 := by
      apply Finset.sum_le_sum
      intro ij _
      have hp : 0 ≤ Real.log 200000000 := Real.log_nonneg (by norm_num)
      rcases weight_range v hq ij with hz | ⟨hl,hu⟩
      · simpa [hz] using hp
      have hm := Real.log_le_log (by norm_num : (0:ℝ) < 200000000⁻¹) hl
      rw [Real.log_inv] at hm
      exact abs_le.mpr ⟨hm,(Real.log_nonpos ((by norm_num : (0:ℝ) ≤ 200000000⁻¹).trans hl)
        hu).trans hp⟩
    _ = _ := by norm_num [Finset.sum_const, nsmul_eq_mul]

theorem variance_of_card {ι : Type*} [Fintype ι] (v : ι → Place) {d : ℝ} (hd : 0 < d)
    (hc : (Fintype.card ι : ℝ) ≤ 100000000*d)
    (hq : ∀ i, (v i).width = 0 → (v i).q ≤ 49000000) : VarianceBudget v d := by
  unfold VarianceBudget finiteEnergyVarianceConstant
  calc
    _ ≤ ∑ _i : ι, (4 * Real.log 200000000)^2 := by
      apply Finset.sum_le_sum
      intro i _
      exact pow_le_pow_left₀ (Local.BallSystem.shellEnergyBound_nonneg _ _)
        (finiteShellEnergyBound_le (v i) (hq i)) _
    _ = (Fintype.card ι : ℝ) * (4 * Real.log 200000000)^2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (100000000*d) * (4 * Real.log 200000000)^2 :=
      mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = _ := by ring

section VariableBounds
variable {ι : Type*} [Fintype ι] {Ω : ι → Type*}
  [∀ i, MeasurableSpace (Ω i)]

private theorem tensor_place_moments (m : (i : ι) → Measure (Ω i)) [∀ i, SigmaFinite (m i)]
    (X Y : (i : ι) → Ω i → ℝ) (Z mean : ι → ℝ) (C : ι → ℝ)
    (hZ : ∀ i, 0 < Z i)
    (hI : ∀ i, Integrable (fun x => Real.exp (-(X i x + Y i x))) (m i))
    (hnorm : ∀ i, ∫ x, Real.exp (-(X i x + Y i x)) ∂m i = Z i)
    (hX : ∀ i, MemLp (X i) 2 (overlapLaw (m i) (X i) (Y i) (Z i)))
    (hY : ∀ i, MemLp (Y i) 2 (overlapLaw (m i) (X i) (Y i) (Z i)))
    (hmeanX : ∀ i, ∫ x, X i x ∂overlapLaw (m i) (X i) (Y i) (Z i) = mean i)
    (hmeanY : ∀ i, ∫ x, Y i x ∂overlapLaw (m i) (X i) (Y i) (Z i) = mean i)
    (hvX : ∀ i, variance (X i) (overlapLaw (m i) (X i) (Y i) (Z i)) ≤ C i)
    (hvY : ∀ i, variance (Y i) (overlapLaw (m i) (X i) (Y i) (Z i)) ≤ C i) :
    let μ := overlapLaw (Measure.pi m) (tensorEnergy X) (tensorEnergy Y) (∏ i, Z i)
    MemLp (tensorEnergy X) 2 μ ∧ MemLp (tensorEnergy Y) 2 μ ∧
      (∫ x, tensorEnergy X x ∂μ) = ∑ i, mean i ∧
      (∫ x, tensorEnergy Y x ∂μ) = ∑ i, mean i ∧
      variance (tensorEnergy X) μ ≤ ∑ i, C i ∧
      variance (tensorEnergy Y) μ ≤ ∑ i, C i := by
  let μ := fun i => overlapLaw (m i) (X i) (Y i) (Z i)
  let _ (i : ι) : IsProbabilityMeasure (μ i) := overlapLaw_probability (m i) (X i) (Y i)
    (hZ i) (hI i) (hnorm i)
  dsimp only
  rw [tensor_overlapLaw m X Y Z hZ hI]
  refine ⟨tensorEnergy_memLp μ X hX, tensorEnergy_memLp μ Y hY, ?_, ?_, ?_, ?_⟩
  · rw [tensorEnergy_integral μ X (fun i => (hX i).integrable (by norm_num))]
    exact Finset.sum_congr rfl (fun i _ => hmeanX i)
  · rw [tensorEnergy_integral μ Y (fun i => (hY i).integrable (by norm_num))]
    exact Finset.sum_congr rfl (fun i _ => hmeanY i)
  · rw [tensorEnergy_variance μ X hX]
    exact Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hvX i)
  · rw [tensorEnergy_variance μ Y hY]
    exact Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hvY i)

end VariableBounds

section Local
variable {G U : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
  [MeasurableSpace U] {μ : Measure G} [SFinite μ] [μ.IsAddRightInvariant]
  (v : Place) (B : Local.BallSystem G μ (residueCard v))
  (S : B.ReciprocalSteps U) (ν : Measure U) [IsProbabilityMeasure ν]

/-- The negative logarithm of the literal local witness profile. -/
abbrev localShellEnergy : G × G → ℝ :=
  B.shellEnergy (periodPower v) (Finset.range 2 ×ˢ Finset.range 2)
    (shellWeightNat v)

/-- The literal support-restricted local displacement/position measure. -/
abbrev localShellOverlapBase : Measure ((ℤ × U) × (G × G)) :=
  B.shellOverlapBase S ν (periodPower v) (Finset.range 2 ×ˢ Finset.range 2)
    (shellWeightNat v)

/-- The normalized actual local overlap law, with its evaluated positive mass. -/
def localShellOverlapLaw : Measure ((ℤ × U) × (G × G)) :=
  overlapLaw (localShellOverlapBase v B S ν)
    (firstEnergy (localShellEnergy v B))
    (secondEnergy (localShellEnergy v B) (fun d => S.step d.1 d.2)) (finiteOverlapMass v)

theorem localShellOverlapLaw_eq (hs : ∀ n, Measurable (S.step n)) :
    localShellOverlapLaw v B S ν =
      B.shellOverlapLaw S ν (periodPower v) (Finset.range 2 ×ˢ Finset.range 2)
        (shellWeightNat v) := by
  unfold localShellOverlapLaw Local.BallSystem.shellOverlapLaw
  rw [← localShellProfile_profileEnergy v B S ν hs]
  rfl

omit [μ.IsAddRightInvariant] in
theorem localShellOverlap_exp_integrable (hs : ∀ n, Measurable (S.step n)) :
    Integrable (fun z => Real.exp (-(firstEnergy (localShellEnergy v B) z +
      secondEnergy (localShellEnergy v B) (fun d => S.step d.1 d.2) z)))
      (localShellOverlapBase v B S ν) :=
  B.shellOverlap_exp_integrable S ν (zero_lt_one.trans (residueCard_gt_one v)) hs _ _ _
    (fun ij _ => shellWeightNat_nonneg v ij)

theorem localShellOverlap_exp_integral (hs : ∀ n, Measurable (S.step n)) :
    (∫ z, Real.exp (-(firstEnergy (localShellEnergy v B) z +
      secondEnergy (localShellEnergy v B) (fun d => S.step d.1 d.2) z))
      ∂localShellOverlapBase v B S ν) = finiteOverlapMass v := by
  rw [← localShellProfile_profileEnergy v B S ν hs]
  exact B.shellOverlap_exp_integral S ν (zero_lt_one.trans (residueCard_gt_one v)) hs _ _ _
    (fun ij _ => shellWeightNat_nonneg v ij)


/-- The actual local first-endpoint mean; no external moment value is supplied. -/
def localShellEnergyMean : ℝ :=
  ∫ z, firstEnergy (localShellEnergy v B) z ∂localShellOverlapLaw v B S ν

theorem localShell_endpoint_moments [MeasurableNeg G] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    (hs : ∀ n, Measurable (S.step n)) :
    MemLp (firstEnergy (localShellEnergy v B)) 2 (localShellOverlapLaw v B S ν) ∧
    MemLp (secondEnergy (localShellEnergy v B) (fun d => S.step d.1 d.2)) 2
      (localShellOverlapLaw v B S ν) ∧
    (∫ z, secondEnergy (localShellEnergy v B) (fun d => S.step d.1 d.2) z
      ∂localShellOverlapLaw v B S ν) = localShellEnergyMean v B S ν ∧
    variance (firstEnergy (localShellEnergy v B)) (localShellOverlapLaw v B S ν) ≤
      finiteShellEnergyBound v ^ 2 ∧
    variance (secondEnergy (localShellEnergy v B) (fun d => S.step d.1 d.2))
      (localShellOverlapLaw v B S ν) ≤ finiteShellEnergyBound v ^ 2 := by
  have hZ : 0 < B.profileEnergy S ν (localShellProfile v B) := by
    rw [localShellProfile_profileEnergy v B S ν hs]
    exact finiteOverlapMass_pos v
  obtain ⟨hX, hY, hm, hvX, hvY⟩ := B.shellOverlapLaw_endpoint_moments S ν
    (zero_lt_one.trans (residueCard_gt_one v)) hs _ _ _
    (fun ij _ => shellWeightNat_nonneg v ij) hZ
  simp only [localShellEnergyMean, localShellOverlapLaw_eq v B S ν hs]
  exact ⟨hX, hY, hm, hvX,hvY⟩

end Local

section Tensor
variable {ι : Type*} [Fintype ι] {G U : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, MeasurableSpace (G i)]
  [∀ i, MeasurableAdd₂ (G i)] [∀ i, MeasurableSpace (U i)]
  (v : ι → Place) (μ : (i : ι) → Measure (G i))
  [∀ i, SigmaFinite (μ i)] [∀ i, (μ i).IsAddRightInvariant]
  (B : (i : ι) → Local.BallSystem (G i) (μ i) (residueCard (v i)))
  (S : (i : ι) → (B i).ReciprocalSteps (U i))
  (ν : (i : ι) → Measure (U i)) [∀ i, IsProbabilityMeasure (ν i)]


/-- The actual summed first endpoint energy. -/
def tensorFiniteFirstEnergy (z : Witness.FiniteEndpointCoordinates G U) : ℝ :=
  ∑ i, firstEnergy (localShellEnergy (v i) (B i)) (z i)

/-- The actual summed second endpoint energy. -/
def tensorFiniteSecondEnergy (z : Witness.FiniteEndpointCoordinates G U) : ℝ :=
  ∑ i, secondEnergy (localShellEnergy (v i) (B i)) (fun d => (S i).step d.1 d.2) (z i)

theorem measurable_tensorFiniteFirstEnergy : Measurable (tensorFiniteFirstEnergy v μ B (U := U)) := by
  apply Finset.measurable_sum
  intro i _
  exact ((B i).shellEnergy_measurable _ _ _).comp
    (measurable_snd.comp (measurable_pi_apply i))

theorem measurable_tensorFiniteSecondEnergy (hs : ∀ i n, Measurable ((S i).step n)) :
    Measurable (tensorFiniteSecondEnergy v μ B S) := by
  apply Finset.measurable_sum
  intro i _
  exact ((B i).shellEnergy_measurable _ _ _).comp
    ((measurable_snd.comp (measurable_pi_apply i)).add
      (((B i).reciprocalSteps_measurable (S i) (hs i)).comp
        (measurable_fst.comp (measurable_pi_apply i))))

/-- The actual product of support-restricted local endpoint measures. -/
def tensorFiniteOverlapBase : Measure (Witness.FiniteEndpointCoordinates G U) :=
  Measure.pi (fun i => localShellOverlapBase (v i) (B i) (S i) (ν i))

instance localShellOverlapBase_sigmaFinite (i : ι) :
    SigmaFinite (localShellOverlapBase (v i) (B i) (S i) (ν i)) := by
  change SigmaFinite (((Measure.count.prod (ν i)).prod ((μ i).prod (μ i))).restrict _)
  infer_instance

instance tensorFiniteOverlapBase_sigmaFinite : SigmaFinite (tensorFiniteOverlapBase v μ B S ν) := by
  unfold tensorFiniteOverlapBase
  infer_instance

/-- The actual normalized supported tensor density. -/
def tensorFiniteOverlapLaw : Measure (Witness.FiniteEndpointCoordinates G U) :=
  overlapLaw (tensorFiniteOverlapBase v μ B S ν)
    (tensorFiniteFirstEnergy v μ B) (tensorFiniteSecondEnergy v μ B S)
    (tensorFiniteOverlapMass v)


theorem tensorFiniteOverlap_exp_integrable (hs : ∀ i n, Measurable ((S i).step n)) :
    Integrable (fun z => Real.exp (-(tensorFiniteFirstEnergy v μ B z+
      tensorFiniteSecondEnergy v μ B S z))) (tensorFiniteOverlapBase v μ B S ν) :=
  tensor_overlap_integrable _ _ _
    (fun i => localShellOverlap_exp_integrable (v i) (B i) (S i) (ν i) (hs i))

theorem tensorFiniteOverlap_exp_integral (hs : ∀ i n, Measurable ((S i).step n)) :
    (∫ z, Real.exp (-(tensorFiniteFirstEnergy v μ B z+tensorFiniteSecondEnergy v μ B S z))
      ∂tensorFiniteOverlapBase v μ B S ν) = tensorFiniteOverlapMass v := by
  refine (tensor_overlap_integral
    (fun i => localShellOverlapBase (v i) (B i) (S i) (ν i))
    (fun i => firstEnergy (localShellEnergy (v i) (B i)))
    (fun i => secondEnergy (localShellEnergy (v i) (B i)) (fun d => (S i).step d.1 d.2))).trans ?_
  exact Finset.prod_congr rfl (fun i _ =>
    localShellOverlap_exp_integral (v i) (B i) (S i) (ν i) (hs i))

theorem tensorFiniteOverlapLaw_probability (hs : ∀ i n, Measurable ((S i).step n)) :
    IsProbabilityMeasure (tensorFiniteOverlapLaw v μ B S ν) :=
  overlapLaw_probability _ _ _ (tensorFiniteOverlapMass_pos v)
    (tensorFiniteOverlap_exp_integrable v μ B S ν hs)
    (tensorFiniteOverlap_exp_integral v μ B S ν hs)

/-- The actual total mean under the independent supported local laws. -/
def tensorFiniteEnergyMean : ℝ := ∑ i, localShellEnergyMean (v i) (B i) (S i) (ν i)

/-- All actual endpoint moments required for concentration, with a constant
depending only on the fixed witness coefficients. -/
theorem tensorFinite_endpoint_moments
    [∀ i, MeasurableNeg (G i)] [∀ i, (μ i).IsAddLeftInvariant] [∀ i, (μ i).IsNegInvariant]
    (hs : ∀ i n, Measurable ((S i).step n)) :
    MemLp (tensorFiniteFirstEnergy v μ B) 2 (tensorFiniteOverlapLaw v μ B S ν) ∧
    MemLp (tensorFiniteSecondEnergy v μ B S) 2 (tensorFiniteOverlapLaw v μ B S ν) ∧
    (∫ z, tensorFiniteFirstEnergy v μ B z ∂tensorFiniteOverlapLaw v μ B S ν) =
      tensorFiniteEnergyMean v μ B S ν ∧
    (∫ z, tensorFiniteSecondEnergy v μ B S z ∂tensorFiniteOverlapLaw v μ B S ν) =
      tensorFiniteEnergyMean v μ B S ν ∧
    variance (tensorFiniteFirstEnergy v μ B) (tensorFiniteOverlapLaw v μ B S ν) ≤
      ∑ i, finiteShellEnergyBound (v i) ^ 2 ∧
    variance (tensorFiniteSecondEnergy v μ B S) (tensorFiniteOverlapLaw v μ B S ν) ≤
      ∑ i, finiteShellEnergyBound (v i) ^ 2 := by
  have hm (i : ι) := localShell_endpoint_moments (v i) (B i) (S i) (ν i) (hs i)
  exact tensor_place_moments
    (fun i => localShellOverlapBase (v i) (B i) (S i) (ν i))
    (fun i => firstEnergy (localShellEnergy (v i) (B i)))
    (fun i => secondEnergy (localShellEnergy (v i) (B i)) (fun d => (S i).step d.1 d.2))
    (fun i => finiteOverlapMass (v i))
    (fun i => localShellEnergyMean (v i) (B i) (S i) (ν i)) (fun i => finiteShellEnergyBound (v i)^2)
    (fun i => finiteOverlapMass_pos (v i))
    (fun i => localShellOverlap_exp_integrable (v i) (B i) (S i) (ν i) (hs i))
    (fun i => localShellOverlap_exp_integral (v i) (B i) (S i) (ν i) (hs i))
    (fun i => (hm i).1) (fun i => (hm i).2.1) (fun _ => rfl)
    (fun i => (hm i).2.2.1) (fun i => (hm i).2.2.2.1) (fun i => (hm i).2.2.2.2)

end Tensor
end UnitDistance.BinaryTower.ProfileDirect.Witness
