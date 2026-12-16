-- Specialized from UnitDistance.MixedTower.Geometry.SIntegerWitnessGraph (see lean/NOTICE).
-- Adapted from UnitDistance.Sqrt241.Geometry.SIntegerWitnessGraph (see lean/NOTICE).
module

public import UnitDistance.SIntegerWitnessGraph
public import UnitDistance.BinaryTower.ProfileDirect.Geometry.SIntegerWitnessModel
public import UnitDistance.SIntegerWitnessAmbient
public import UnitDistance.BinaryTower.ProfileDirect.Geometry.SIntegerWitnessConcentration
public import UnitDistance.BinaryTower.ProfileDirect.Geometry.SIntegerWitnessPeriodSeparation
public import UnitDistance.GeometryConcentratedTransfer
public import UnitDistance.BinaryTower.ProfileDirect.Geometry.RelativeWitnessAmplitude
public import UnitDistance.IdealRootDiscriminant
public import UnitDistance.BinaryTower.ProfileDirect.Geometry.RelativeArithmeticAmplitude
public import UnitDistance.BinaryTower.ProfileDirect.Geometry.SIntegerMixedOverlap
public import UnitDistance.BinaryTower.ProfileDirect.Geometry.SIntegerPairedCoordinates
public import UnitDistance.BinaryTower.ProfileDirect.Geometry.SIntegerWitnessWindow
public import UnitDistance.BinaryTower.ProfileDirect.Target
public import UnitDistance.BinaryTower.ProfileDirect.Geometry.TensorFiniteFunctional
public import UnitDistance.BinaryTower.ProfileDirect.Geometry.TensorMixedOverlap
public import UnitDistance.BinaryTower.ProfileDirect.Geometry.TensorMixedVolume
public import UnitDistance.BinaryTower.ProfileDirect.Witness

@[expose] public section
set_option backward.privateInPublic true

/-! Copy of `UnitDistance.SIntegerWitnessGraph` for the witness `UnitDistance.BinaryTower.ProfileDirect.Witness`:
only its witness-dependent declarations, moved to `UnitDistance.BinaryTower.ProfileDirect`;
generic declarations are used from the original. -/
set_option autoImplicit false


/-! # Actual weighted S-integer unit-distance graphs

All windows, vertices, norm-one steps, unit-log averaging, relative ideal
classes, and measure normalizations are constructed from the stated fields.
The remaining inputs specify the arithmetic prime data and field bounds.
-/

noncomputable section
set_option synthInstance.maxSize 512
open Set MeasureTheory NumberField NumberField.InfinitePlace NumberField.Units IsDedekindDomain
open scoped Classical BigOperators ENNReal nonZeroDivisors
namespace UnitDistance.BinaryTower.ProfileDirect.SIntegerCRT
open UnitDistance.RelativeIdealCosets UnitDistance.RelativeUnits UnitDistance.Local.ValuedHaar UnitDistance.Witness UnitDistance.NumberFieldAnalysis

variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] [Algebra.IsQuadraticExtension F K] [IsTotallyComplex K]
  {S : Type*} [Fintype S] {ι : K ≃ₐ[F] K}

local instance graphLocalMeasurableSpace (v : HeightOneSpectrum (𝓞 K)) :
    MeasurableSpace (v.adicCompletion K) := borel (v.adicCompletion K)
local instance graphLocalBorelSpace (v : HeightOneSpectrum (𝓞 K)) :
    BorelSpace (v.adicCompletion K) := ⟨rfl⟩

/-- A finite ordinary planar set attaining the actual weighted-shell
arithmetic amplitude. No geometric model or edge bound is assumed. -/
theorem witnessSInteger_arithmetic_graph (hι : ι ≠ 1) (hb : 0 < nrRealPlaces F)
    (D : PrimePairFamily ι S) (v : S → Place)
    (hQ : ∀ s, (Ideal.absNorm (D.prime (s, false)).asIdeal : ℝ) = BinaryTower.ProfileDirect.Witness.residueCard (v s))
    (hbudget : BinaryTower.ProfileDirect.Witness.VarianceBudget v (Module.finrank ℚ F))
    (hperiod : Analytic.D18.period ≤ BinaryTower.ProfileDirect.Witness.periodRate v (Module.finrank ℚ F))
    (hdisc : EuclideanIdeal.logarithmicRootDiscriminant K ≤ Analytic.D18.ℓ)
    {ε : ℝ} (hε : 0 < ε)
    (hlarge : 4*BinaryTower.ProfileDirect.Witness.mixedEnergyVarianceConstant ≤ ε^2*(Module.finrank ℚ F:ℝ)) :
    ∃ U : Finset ℂ, 0 < U.card ∧
      (U.card:ℝ) ≤
        2*BinaryTower.ProfileDirect.Witness.mixedPositionMass v (RealPlaceIndex F) (PairPlaceIndex F)*
          Real.exp (BinaryTower.ProfileDirect.Witness.p*(witnessOverlapMean D v hQ+ε*(Module.finrank ℚ F:ℝ)))/arithmeticCovolume K ∧
      BinaryTower.ProfileDirect.RelativeUnits.arithmeticAmplitude ι (BinaryTower.ProfileDirect.Witness.tensorFiniteFunctional v) ε ≤ unitPairs U/(U.card:ℝ)^exponent := by
  letI := differenceLattice_discrete ι hι
  letI := differenceLattice_isZLattice ι hι
  letI : Fintype (torsion K) := Fintype.ofFinite _
  letI := SIntegerCRT.diagonalSIntegers_vaddInvariant D.prime
  letI : VAddInvariantMeasure (differenceLattice ι) (PairPlaceIndex F → ℝ) volume :=
    (inferInstance : VAddInvariantMeasure (differenceLattice ι).toAddSubgroup _ volume)
  let mean := witnessOverlapMean D v hQ
  let T := mean+ε*(Module.finrank ℚ F:ℝ)
  let A := BinaryTower.ProfileDirect.Witness.mixedPositionMass v (RealPlaceIndex F) (PairPlaceIndex F)
  let Z := BinaryTower.ProfileDirect.Witness.mixedOverlapMass v (RealPlaceIndex F) (PairPlaceIndex F)
  let Ω := witnessSAdicWindow hι D v 0 T
  let Φ : WitnessLabel v → (PairPlaceIndex F → ℝ) → ℝ≥0∞ :=
    fun n => witnessOverlapProfile D v hQ T n.val
  obtain ⟨model, hweighted⟩ := exists_witnessWeightedWindowModel hι hb D v hQ T
  have hbase0 : SIntegerCRT.semiLocalHaar D.prime Ω ≠ 0 :=
    witnessSAdicWindow_volume_positive hι D v hQ hbudget hε hlarge
  have hbasefin : SIntegerCRT.semiLocalHaar D.prime Ω ≠ ∞ := by
    rw [show Ω = witnessSAdicWindow hι D v 0 T from rfl, witnessSAdicWindow_volume_mixed hι D v hQ T]
    exact BinaryTower.ProfileDirect.Witness.mixed_supportedWindow_finite v (SIntegerCRT.witnessPairHaar D) (witnessPairBallSystem D v hQ) T
  have hVolume : (SIntegerCRT.semiLocalHaar D.prime Ω).toReal ≤ A*Real.exp (BinaryTower.ProfileDirect.Witness.p*T) := by
    rw [show Ω = witnessSAdicWindow hι D v 0 T from rfl, witnessSAdicWindow_volume_mixed hι D v hQ T]
    simpa only [A, measureReal_def, mul_comm] using BinaryTower.ProfileDirect.Witness.mixed_supportedWindow_volume_bound
      (β := RealPlaceIndex F) (γ := PairPlaceIndex F) v (SIntegerCRT.witnessPairHaar D)
      (witnessPairBallSystem D v hQ) T
  obtain ⟨U, hU0, hUB, hratio⟩ := model.concentrated_transfer
    volume (relativeLogDomain ι hι) (relativeLogDomain_fundamental ι hι)
    (relativeLogDomain_finite ι hι) (relativeLogDomain_positive ι hι)
    (SIntegerCRT.diagonalSIntegers D.prime) (SIntegerCRT.semiLocalHaar D.prime)
    (SIntegerCRT.productDomain D.prime 0) (SIntegerCRT.productDomain_fundamental D.prime
      (fun a b h => D.distinct (congrArg (fun p => p.asIdeal) h)) 0)
    (SIntegerCRT.productDomain_finite D.prime 0) Ω Φ
    A (arithmeticCovolume K) BinaryTower.ProfileDirect.Witness.p increment Z ε (Module.finrank ℚ F) mean
    hbase0 hbasefin
    (fun n => measurable_witnessOverlapProfile D v hQ T n.val)
    (fun n => witnessOverlapProfile_integral_finite D v hQ T n.val)
    (BinaryTower.ProfileDirect.Witness.mixedPositionMass_pos v) arithmeticCovolume_pos (BinaryTower.ProfileDirect.Witness.mixedOverlapMass_pos v)
    BinaryTower.ProfileDirect.Witness.witness_basic.2.2.1.le increment_pos.le BinaryTower.ProfileDirect.Witness.p_mul_exponent
    (witnessOverlapProfile_concentration D v hQ hbudget hε hlarge)
    hVolume (fun n₀ h r => by
      simpa only [A, BinaryTower.ProfileDirect.Witness.mixedPositionMass, arithmeticCovolume, absoluteDiscriminant_eq_abs,
        mul_assoc] using hweighted n₀ h r
          (witnessPeriod_fourier_separation D v hQ hperiod hdisc n₀.val))
  refine ⟨U, hU0, hUB, ?_⟩
  rw [exponent_eq]
  have hfunc := BinaryTower.ProfileDirect.Witness.mixedFunctional_eq v (β := RealPlaceIndex F) (γ := PairPlaceIndex F)
  change Z/A^(1+increment) = _ at hfunc
  rw [hfunc] at hratio
  simpa only [BinaryTower.ProfileDirect.RelativeUnits.arithmeticAmplitude, relativeUnitMass, relativeMassDenominator_eq_classQuotient,
    torsionOrder, Nat.card_eq_fintype_card, relativeLogDomain_volumeReal, mul_assoc] using hratio

/-- Complete exponential normalization of the actual S-integer graph.
Only ordinary arithmetic data and the explicit concentration size enter. -/
theorem witnessSInteger_exponential_graph (hunr : FiniteUnramified F K)
    (hι : ι ≠ 1) (hb : 0 < nrRealPlaces F)
    (D : PrimePairFamily ι S) (v : S → Place)
    (hQ : ∀ s, (Ideal.absNorm (D.prime (s, false)).asIdeal : ℝ) = BinaryTower.ProfileDirect.Witness.residueCard (v s))
    (hbudget : BinaryTower.ProfileDirect.Witness.VarianceBudget v (Module.finrank ℚ F))
    (hperiod : Analytic.D18.period ≤ BinaryTower.ProfileDirect.Witness.periodRate v (Module.finrank ℚ F))
    (hdisc : Real.log (rootDiscriminant F) ≤ Analytic.D18.ℓ)
    {ε : ℝ} (hε : 0 < ε)
    (hlarge : 4*BinaryTower.ProfileDirect.Witness.mixedEnergyVarianceConstant ≤ ε^2*(Module.finrank ℚ F:ℝ)) :
    ∃ U : Finset ℂ, 0 < U.card ∧
      Real.exp ((Module.finrank ℚ F:ℝ)*BinaryTower.ProfileDirect.RelativeUnits.arithmeticRate F K (BinaryTower.ProfileDirect.Witness.finiteRate v (Module.finrank ℚ F)) ε)/(2:ℝ)^(3+increment) ≤
        unitPairs U/(U.card:ℝ)^exponent := by
  obtain ⟨U, hU0, _, hU⟩ := witnessSInteger_arithmetic_graph hι hb D v hQ hbudget hperiod
    (by rwa [EuclideanIdeal.logarithmicRootDiscriminant_eq_base F K hunr]) hε hlarge
  refine ⟨U, hU0, ?_⟩
  rwa [BinaryTower.ProfileDirect.RelativeUnits.witnessArithmeticAmplitude_eq_exp hunr ι hι hb v] at hU


end UnitDistance.BinaryTower.ProfileDirect.SIntegerCRT
