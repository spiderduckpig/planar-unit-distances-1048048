-- Specialized from UnitDistance.MixedTower.Geometry.SIntegerMixedInvariance (see lean/NOTICE).
-- Adapted from UnitDistance.Sqrt241.Geometry.SIntegerMixedInvariance (see lean/NOTICE).
module

public import UnitDistance.SIntegerMixedInvariance
public import UnitDistance.BinaryTower.ProfileSix.Geometry.SIntegerMixedCoordinates
public import UnitDistance.BinaryTower.ProfileSix.Geometry.TensorPhaseInvariance
public import UnitDistance.LocalUnitInvariance
public import UnitDistance.BinaryTower.ProfileSix.Geometry.SIntegerPairedCoordinates
public import UnitDistance.BinaryTower.ProfileSix.Geometry.TensorFiniteProfiles
public import UnitDistance.BinaryTower.ProfileSix.Geometry.TensorMixedCoordinates
public import UnitDistance.BinaryTower.ProfileSix.Witness
public import UnitDistance.BinaryTower.ProfileSix.Geometry.Balls

@[expose] public section
set_option backward.privateInPublic true

/-! Copy of `UnitDistance.SIntegerMixedInvariance` for the witness `UnitDistance.BinaryTower.ProfileSix.Witness`:
only its witness-dependent declarations, moved to `UnitDistance.BinaryTower.ProfileSix`;
generic declarations are used from the original. -/
set_option autoImplicit false


/-! # Actual phase and valuation-unit invariance of the common mixed window -/

noncomputable section
set_option synthInstance.maxSize 512
open Set MeasureTheory NumberField IsDedekindDomain
open scoped Classical BigOperators nonZeroDivisors

namespace UnitDistance.BinaryTower.ProfileSix.SIntegerCRT
open UnitDistance.RelativeIdealCosets UnitDistance.RelativeUnits UnitDistance.Local.ValuedHaar UnitDistance.Witness

variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] [Algebra.IsQuadraticExtension F K] [IsTotallyComplex K]
  {S : Type*} [Fintype S] {ι : K ≃ₐ[F] K}

local instance invarianceLocalMeasurableSpace (v : HeightOneSpectrum (𝓞 K)) :
    MeasurableSpace (v.adicCompletion K) := borel (v.adicCompletion K)
local instance invarianceLocalBorelSpace (v : HeightOneSpectrum (𝓞 K)) :
    BorelSpace (v.adicCompletion K) := ⟨rfl⟩

variable (D : PrimePairFamily ι S) (x y : SIntegerCRT.WitnessMixedPosition D)
  (hc : ∀ i, ‖x.1.1 i‖ = ‖y.1.1 i‖)
  (hp₁ : ∀ j, ‖(x.1.2 j).1‖ = ‖(y.1.2 j).1‖)
  (hp₂ : ∀ j, ‖(x.1.2 j).2‖ = ‖(y.1.2 j).2‖)
  (hf₁ : ∀ s, intValuation (SIntegerCRT.WitnessLocalType D s) (x.2 s).1 =
    intValuation (SIntegerCRT.WitnessLocalType D s) (y.2 s).1)
  (hf₂ : ∀ s, intValuation (SIntegerCRT.WitnessLocalType D s) (x.2 s).2 =
    intValuation (SIntegerCRT.WitnessLocalType D s) (y.2 s).2)


theorem witnessMixedRotation_localProfile (v : S → Place)
    (hQ : ∀ s, (Ideal.absNorm (D.prime (s, false)).asIdeal : ℝ) = BinaryTower.ProfileSix.Witness.residueCard (v s))
    (z : SIntegerCRT.WitnessMixedPosition D) (s : S) :
    BinaryTower.ProfileSix.Witness.localShellProfile (v s) (witnessPairBallSystem D v hQ s)
        ((SIntegerCRT.witnessMixedRotation D x y hc hp₁ hp₂ hf₁ hf₂ z).2 s) =
      BinaryTower.ProfileSix.Witness.localShellProfile (v s) (witnessPairBallSystem D v hQ s) (z.2 s) :=
  (witnessPairBallSystem D v hQ s).shellProfile_invariant
    (valuationRotation (SIntegerCRT.WitnessLocalType D s) (x.2 s).1 (y.2 s).1 (hf₁ s))
    (valuationRotation (SIntegerCRT.WitnessLocalType D s) (x.2 s).2 (y.2 s).2 (hf₂ s))
    (valuationRotation_preserves_ball _ _ _ (hf₁ s))
    (valuationRotation_preserves_ball _ _ _ (hf₂ s)) _ _ _ _

theorem witnessMixedRotation_profile (v : S → Place)
    (hQ : ∀ s, (Ideal.absNorm (D.prime (s, false)).asIdeal : ℝ) = BinaryTower.ProfileSix.Witness.residueCard (v s))
    (z : SIntegerCRT.WitnessMixedPosition D) :
    BinaryTower.ProfileSix.Witness.tensorFiniteProfile v (SIntegerCRT.witnessPairHaar D) (witnessPairBallSystem D v hQ)
        (SIntegerCRT.witnessMixedRotation D x y hc hp₁ hp₂ hf₁ hf₂ z).2 =
      BinaryTower.ProfileSix.Witness.tensorFiniteProfile v (SIntegerCRT.witnessPairHaar D) (witnessPairBallSystem D v hQ) z.2 := by
  exact Finset.prod_congr rfl (fun s _ =>
    witnessMixedRotation_localProfile D x y hc hp₁ hp₂ hf₁ hf₂ v hQ z s)

theorem witnessMixedRotation_energy (v : S → Place)
    (hQ : ∀ s, (Ideal.absNorm (D.prime (s, false)).asIdeal : ℝ) = BinaryTower.ProfileSix.Witness.residueCard (v s))
    (z : SIntegerCRT.WitnessMixedPosition D) :
    BinaryTower.ProfileSix.Witness.mixedPositionEnergy v (SIntegerCRT.witnessPairHaar D) (witnessPairBallSystem D v hQ)
        (SIntegerCRT.witnessMixedRotation D x y hc hp₁ hp₂ hf₁ hf₂ z) =
      BinaryTower.ProfileSix.Witness.mixedPositionEnergy v (SIntegerCRT.witnessPairHaar D) (witnessPairBallSystem D v hQ) z := by
  unfold BinaryTower.ProfileSix.Witness.mixedPositionEnergy
  rw [show (SIntegerCRT.witnessMixedRotation D x y hc hp₁ hp₂ hf₁ hf₂ z).1 =
    tensorPhaseEquiv x.1 y.1 hc hp₁ hp₂ z.1 from rfl,
    BinaryTower.ProfileSix.Witness.tensorPositionEnergy_phase]
  congr 1
  exact Finset.sum_congr rfl (fun s _ => congrArg (fun r => -Real.log r)
    (witnessMixedRotation_localProfile D x y hc hp₁ hp₂ hf₁ hf₂ v hQ z s))

theorem witnessMixedRotation_window (v : S → Place)
    (hQ : ∀ s, (Ideal.absNorm (D.prime (s, false)).asIdeal : ℝ) = BinaryTower.ProfileSix.Witness.residueCard (v s))
    (T : ℝ) (z : SIntegerCRT.WitnessMixedPosition D) :
    SIntegerCRT.witnessMixedRotation D x y hc hp₁ hp₂ hf₁ hf₂ z ∈
      supportedWindow (BinaryTower.ProfileSix.Witness.mixedPositionSupport v (SIntegerCRT.witnessPairHaar D) (witnessPairBallSystem D v hQ))
        (BinaryTower.ProfileSix.Witness.mixedPositionEnergy v (SIntegerCRT.witnessPairHaar D) (witnessPairBallSystem D v hQ)) T ↔
    z ∈ supportedWindow (BinaryTower.ProfileSix.Witness.mixedPositionSupport v (SIntegerCRT.witnessPairHaar D) (witnessPairBallSystem D v hQ))
        (BinaryTower.ProfileSix.Witness.mixedPositionEnergy v (SIntegerCRT.witnessPairHaar D) (witnessPairBallSystem D v hQ)) T := by
  change (_ ≠ 0 ∧ _ ≤ T) ↔ (_ ≠ 0 ∧ _ ≤ T)
  rw [witnessMixedRotation_profile D x y hc hp₁ hp₂ hf₁ hf₂ v hQ,
    witnessMixedRotation_energy D x y hc hp₁ hp₂ hf₁ hf₂ v hQ]

include hc hp₁ hp₂ hf₁ hf₂ in
/-- The full common sum-energy window, rather than separate local sublevel
sets, has overlap depending only on the individual norms and valuations. -/
theorem witnessMixed_overlap_eq_of_norm_valuation_eq (v : S → Place)
    (hQ : ∀ s, (Ideal.absNorm (D.prime (s, false)).asIdeal : ℝ) = BinaryTower.ProfileSix.Witness.residueCard (v s))
    (T : ℝ) :
    let W := supportedWindow
      (BinaryTower.ProfileSix.Witness.mixedPositionSupport v (SIntegerCRT.witnessPairHaar D) (witnessPairBallSystem D v hQ))
      (BinaryTower.ProfileSix.Witness.mixedPositionEnergy v (SIntegerCRT.witnessPairHaar D) (witnessPairBallSystem D v hQ)) T
    mixedPositionMeasure (SIntegerCRT.witnessPairHaar D) (overlapSet W x) =
      mixedPositionMeasure (SIntegerCRT.witnessPairHaar D) (overlapSet W y) := by
  intro W
  let e := SIntegerCRT.witnessMixedRotation D x y hc hp₁ hp₂ hf₁ hf₂
  have hpre : e ⁻¹' overlapSet W y = overlapSet W x := by
    ext z
    change (e z ∈ W ∧ e z+y ∈ W) ↔ (z ∈ W ∧ z+x ∈ W)
    rw [← SIntegerCRT.witnessMixedRotation_apply D x y hc hp₁ hp₂ hf₁ hf₂, ← map_add]
    exact and_congr (witnessMixedRotation_window D x y hc hp₁ hp₂ hf₁ hf₂ v hQ T z)
      (witnessMixedRotation_window D x y hc hp₁ hp₂ hf₁ hf₂ v hQ T (z+x))
  have hW : MeasurableSet W := measurableSet_supportedWindow
    (BinaryTower.ProfileSix.Witness.measurableSet_mixedPositionSupport v (SIntegerCRT.witnessPairHaar D) (witnessPairBallSystem D v hQ))
    (BinaryTower.ProfileSix.Witness.measurable_mixedPositionEnergy v (SIntegerCRT.witnessPairHaar D) (witnessPairBallSystem D v hQ)) T
  rw [← hpre]
  exact (SIntegerCRT.witnessMixedRotation_measurePreserving D x y hc hp₁ hp₂ hf₁ hf₂).measure_preimage
    (hW.inter (hW.preimage (measurable_id.add_const _))).nullMeasurableSet

end UnitDistance.BinaryTower.ProfileSix.SIntegerCRT
