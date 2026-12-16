-- Specialized from UnitDistance.MixedTower.Geometry.SIntegerWitnessWindow (see lean/NOTICE).
-- Adapted from UnitDistance.Sqrt241.Geometry.SIntegerWitnessWindow (see lean/NOTICE).
module

public import UnitDistance.SIntegerWitnessWindow
public import UnitDistance.BinaryTower.ProfileDirect.Geometry.SIntegerWitnessProfile
public import UnitDistance.BinaryTower.ProfileDirect.Geometry.SIntegerProfileBound
public import UnitDistance.BinaryTower.ProfileDirect.Geometry.RelativeFieldEnergy
public import UnitDistance.GeometryEnergy
public import UnitDistance.BinaryTower.ProfileDirect.Geometry.RelativeFieldProfile
public import UnitDistance.BinaryTower.ProfileDirect.Geometry.TensorFiniteProfiles
public import UnitDistance.BinaryTower.ProfileDirect.Witness
public import UnitDistance.BinaryTower.ProfileDirect.Geometry.Balls

@[expose] public section
set_option backward.privateInPublic true

/-! Copy of `UnitDistance.SIntegerWitnessWindow` for the witness `UnitDistance.BinaryTower.ProfileDirect.Witness`:
only its witness-dependent declarations, moved to `UnitDistance.BinaryTower.ProfileDirect`;
generic declarations are used from the original. -/
set_option autoImplicit false


/-!
# The actual common S-integer witness window

The energy is the sum of the actual field archimedean energy and the negative
logarithm of the literal finite shell profile. Its supported sublevel set is
compact. The original Poisson estimate gives a uniform vertex bound for every
translate and archimedean deformation, including every signed reference shift.
-/

noncomputable section
open Set MeasureTheory NumberField NumberField.InfinitePlace IsDedekindDomain
open scoped Classical BigOperators nonZeroDivisors

namespace UnitDistance.BinaryTower.ProfileDirect.SIntegerCRT
open UnitDistance.RelativeIdealCosets UnitDistance.RelativeUnits

variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] [Algebra.IsQuadraticExtension F K]
  {S : Type*} [Fintype S] {ι : K ≃ₐ[F] K}

local instance windowLocalMeasurableSpace (P : S × Bool → HeightOneSpectrum (𝓞 K)) (t : S × Bool) :
    MeasurableSpace ((P t).adicCompletion K) := borel ((P t).adicCompletion K)
local instance windowLocalBorelSpace (P : S × Bool → HeightOneSpectrum (𝓞 K)) (t : S × Bool) :
    BorelSpace ((P t).adicCompletion K) := ⟨rfl⟩

/-- The finite energy is interpreted only on the profile support. -/
def witnessFiniteEnergy (D : PrimePairFamily ι S) (v : S → Place) (n₀ : S → ℤ)
    (x : SIntegerCRT.LocalProduct D.prime) : ℝ := -Real.log (witnessFiniteProfile D v n₀ x)

/-- A literal finite sum of the fixed coefficient log bounds. -/
def witnessFiniteEnergyBound (v : S → Place) : ℝ :=
  ∑ s : S, Local.BallSystem.shellEnergyBound (Finset.range 2 ×ˢ Finset.range 2)
    (Witness.shellWeightNat (v s))

theorem witnessFiniteEnergy_continuous (D : PrimePairFamily ι S) (v : S → Place)
    (n₀ : S → ℤ) : Continuous (witnessFiniteEnergy D v n₀) :=
  ((witnessFiniteProfile_locallyConstant D v n₀).comp (fun r => -Real.log r)).continuous

theorem witnessFiniteEnergy_norm_le (D : PrimePairFamily ι S) (v : S → Place)
    (n₀ : S → ℤ) (x : SIntegerCRT.LocalProduct D.prime) :
    ‖witnessFiniteEnergy D v n₀ x‖ ≤ witnessFiniteEnergyBound v := by
  by_cases hx : witnessFiniteProfile D v n₀ x = 0
  · simp only [witnessFiniteEnergy, hx, Real.log_zero, neg_zero, norm_zero]
    exact Finset.sum_nonneg fun _ _ => Local.BallSystem.shellEnergyBound_nonneg _ _
  · have hn : ∀ s ∈ (Finset.univ : Finset S),
        witnessPairFactor D v s (scaled D n₀ x s) ≠ 0 := Finset.prod_ne_zero_iff.mp hx
    rw [witnessFiniteEnergy,witnessFiniteProfile,norm_neg,Real.log_prod hn]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro s _
    rw [← norm_neg]
    exact Local.BallSystem.shellEnergy_norm_le _ _ _ _ (scaled D n₀ x s)

theorem witnessFiniteEnergy_weight (D : PrimePairFamily ι S) (v : S → Place)
    (n₀ : S → ℤ) {x : SIntegerCRT.LocalProduct D.prime}
    (hx : x ∈ Function.support (witnessFiniteProfile D v n₀)) :
    Real.exp (-Witness.p*witnessFiniteEnergy D v n₀ x) = witnessFiniteWeight D v n₀ x := by
  rw [witnessFiniteWeight_eq_rpow, witnessFiniteEnergy,
    Real.rpow_def_of_pos (lt_of_le_of_ne (witnessFiniteProfile_nonneg D v n₀ x) (Ne.symm hx))]
  congr 1
  ring

set_option maxHeartbeats 1200000 in
theorem witnessFiniteProfile_support_compact (D : PrimePairFamily ι S) (v : S → Place)
    (n₀ : S → ℤ) : IsCompact (Function.support (witnessFiniteProfile D v n₀)) := by
  have hc (s : S) : IsCompact (tsupport (witnessPairFactor D v s)) :=
    (Local.ValuedHaar.ballSystem ((D.prime (s,false)).adicCompletion K)).shellProfile_hasCompactSupport
      (Local.ValuedHaar.ball_compact _) (Witness.periodPower (v s))
      (Finset.range 2 ×ˢ Finset.range 2) (Witness.shellWeightNat (v s))
  have hk := (isCompact_univ_pi hc).image (scaledHomeomorph D n₀).symm.continuous
  apply hk.of_isClosed_subset
    ((witnessFiniteProfile_locallyConstant D v n₀).isClopen_fiber 0).isOpen.isClosed_compl
  intro x hx
  refine ⟨scaled D n₀ x,?_,(scaled D n₀).symm_apply_apply x⟩
  intro s _
  exact subset_tsupport _ (Finset.prod_ne_zero_iff.mp hx s (Finset.mem_univ s))

variable [IsTotallyComplex K]

/-- Literal mixed archimedean and finite-place energy. -/
def witnessSAdicEnergy (hι : ι ≠ 1) (D : PrimePairFamily ι S) (v : S → Place)
    (n₀ : S → ℤ) (x : EuclideanIdeal.Space K × SIntegerCRT.LocalProduct D.prime) : ℝ :=
  BinaryTower.ProfileDirect.RelativeUnits.relativeEnergy ι hι x.1 + witnessFiniteEnergy D v n₀ x.2

def witnessSAdicSupport (D : PrimePairFamily ι S) (v : S → Place) (n₀ : S → ℤ) :
    Set (EuclideanIdeal.Space K × SIntegerCRT.LocalProduct D.prime) :=
  Set.univ ×ˢ Function.support (witnessFiniteProfile D v n₀)

def witnessSAdicWindow (hι : ι ≠ 1) (D : PrimePairFamily ι S) (v : S → Place)
    (n₀ : S → ℤ) (T : ℝ) : Set (EuclideanIdeal.Space K × SIntegerCRT.LocalProduct D.prime) :=
  supportedWindow (witnessSAdicSupport D v n₀) (witnessSAdicEnergy hι D v n₀) T

theorem witnessSAdicEnergy_continuous (hι : ι ≠ 1) (D : PrimePairFamily ι S)
    (v : S → Place) (n₀ : S → ℤ) : Continuous (witnessSAdicEnergy hι D v n₀) :=
  ((BinaryTower.ProfileDirect.RelativeUnits.continuous_relativeEnergy ι hι).comp continuous_fst).add
    ((witnessFiniteEnergy_continuous D v n₀).comp continuous_snd)

theorem witnessSAdicEnergy_weight (hι : ι ≠ 1) (D : PrimePairFamily ι S)
    (v : S → Place) (n₀ : S → ℤ) {x : EuclideanIdeal.Space K × SIntegerCRT.LocalProduct D.prime}
    (hx : x ∈ witnessSAdicSupport D v n₀) :
    Real.exp (-Witness.p*witnessSAdicEnergy hι D v n₀ x) =
      BinaryTower.ProfileDirect.RelativeUnits.relativeProfile ι hι x.1*witnessFiniteWeight D v n₀ x.2 := by
  rw [witnessSAdicEnergy, mul_add, Real.exp_add, BinaryTower.ProfileDirect.RelativeUnits.relativeEnergy_weight_p,
    witnessFiniteEnergy_weight D v n₀ hx.2]

theorem witnessSAdicWindow_compact (hι : ι ≠ 1) (D : PrimePairFamily ι S)
    (v : S → Place) (n₀ : S → ℤ) (T : ℝ) :
    IsCompact (witnessSAdicWindow hι D v n₀ T) := by
  apply ((BinaryTower.ProfileDirect.RelativeUnits.isCompact_relativeEnergy_window ι hι (T+witnessFiniteEnergyBound v)).prod
    (witnessFiniteProfile_support_compact D v n₀)).of_isClosed_subset
  · exact (isClosed_univ.prod (witnessFiniteProfile_support_compact D v n₀).isClosed).inter
      (isClosed_le (witnessSAdicEnergy_continuous hι D v n₀) continuous_const)
  · intro x hx
    refine ⟨?_, hx.1.2⟩
    have hb := neg_le_of_abs_le (show |witnessFiniteEnergy D v n₀ x.2| ≤
      witnessFiniteEnergyBound v by simpa only [Real.norm_eq_abs] using witnessFiniteEnergy_norm_le D v n₀ x.2)
    change BinaryTower.ProfileDirect.RelativeUnits.relativeEnergy ι hι x.1 ≤ T+witnessFiniteEnergyBound v
    have ht : BinaryTower.ProfileDirect.RelativeUnits.relativeEnergy ι hι x.1 + witnessFiniteEnergy D v n₀ x.2 ≤ T := hx.2
    linarith

theorem witnessSAdicSupport_measurable (D : PrimePairFamily ι S) (v : S → Place)
    (n₀ : S → ℤ) : MeasurableSet (witnessSAdicSupport D v n₀) :=
  MeasurableSet.univ.prod (measurableSet_support (witnessFiniteProfile_measurable D v n₀))


/-- The uniform S-integer weight bound for the actual finite shell witness. -/
theorem witnessSAdic_weight_sum_le (hι : ι ≠ 1) (D : PrimePairFamily ι S)
    (v : S → Place)
    (hQ : ∀ s, (Ideal.absNorm (D.prime (s, false)).asIdeal : ℝ) = Witness.residueCard (v s))
    (n₀ : S → ℤ)
    (hgap : Real.log 2+2*Real.log 5+407/1000 ≤
      94 * EuclideanIdeal.dualScale K (SIntegerCRT.periodIdeal D.prime (witnessPeriodExponent v n₀)))
    (h : PairPlaceIndex F → ℝ) (r : EuclideanIdeal.Space K) (t : SIntegerCRT.LocalProduct D.prime)
    (s : Finset ((Set.range D.prime).integer K)) :
    (∑ x ∈ s, BinaryTower.ProfileDirect.RelativeUnits.relativeProfile ι hι
      (EuclideanIdeal.deformation K (reciprocalLogScale ι hι h)
        (r+EuclideanIdeal.embedding K x.val)) * witnessFiniteWeight D v n₀ (SIntegerCRT.localEmbedding D.prime x.val+t)) ≤
      2*(Witness.compactMass^nrRealPlaces F*Witness.pairMass^nrComplexPlaces F)*
        Witness.tensorFiniteMass v / ((2⁻¹ : ℝ)^nrComplexPlaces K*Real.sqrt |(discr K : ℝ)|) := by
  simpa only [witnessFiniteWeight_integral D v hQ n₀] using
    BinaryTower.ProfileDirect.RelativeUnits.sInteger_relativeProfile_sum_le ι hι D.prime (SIntegerCRT.primePair_injective D) _ hgap
      (witnessFiniteWeight D v n₀) (witnessFiniteWeight_nonneg D v n₀)
      (witnessFiniteWeight_integrable D v hQ n₀)
      (fun z hz x => witnessFiniteWeight_period D v n₀ hz x) h r t s


end UnitDistance.BinaryTower.ProfileDirect.SIntegerCRT
