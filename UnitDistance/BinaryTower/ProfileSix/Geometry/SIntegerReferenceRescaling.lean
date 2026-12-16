-- Specialized from UnitDistance.MixedTower.Geometry.SIntegerReferenceRescaling (see lean/NOTICE).
-- Adapted from UnitDistance.Sqrt241.Geometry.SIntegerReferenceRescaling (see lean/NOTICE).
module

public import UnitDistance.SIntegerReferenceRescaling
public import UnitDistance.LocalReciprocalRescaling
public import UnitDistance.BinaryTower.ProfileSix.Geometry.SIntegerPairedCoordinates
public import UnitDistance.BinaryTower.ProfileSix.Geometry.SIntegerWitnessWindow
public import UnitDistance.BinaryTower.ProfileSix.Geometry.LocalOneDimensionalProfiles
public import UnitDistance.BinaryTower.ProfileSix.Geometry.RelativeFieldEnergy
public import UnitDistance.BinaryTower.ProfileSix.Geometry.SIntegerWitnessProfile
public import UnitDistance.BinaryTower.ProfileSix.Geometry.TensorFiniteProfiles
public import UnitDistance.BinaryTower.ProfileSix.Witness
public import UnitDistance.BinaryTower.ProfileSix.Geometry.Balls

@[expose] public section
set_option backward.privateInPublic true

/-! Copy of `UnitDistance.SIntegerReferenceRescaling` for the witness `UnitDistance.BinaryTower.ProfileSix.Witness`:
only its witness-dependent declarations, moved to `UnitDistance.BinaryTower.ProfileSix`;
generic declarations are used from the original. -/
set_option autoImplicit false


/-! # Actual reference-label reciprocal rescaling and unchanged common-window volume -/

noncomputable section
open Set MeasureTheory NumberField IsDedekindDomain
open scoped Classical BigOperators nonZeroDivisors

namespace UnitDistance.BinaryTower.ProfileSix.SIntegerCRT
open UnitDistance.RelativeIdealCosets UnitDistance.RelativeCompletion UnitDistance.Local.ValuedHaar

variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] [Algebra.IsQuadraticExtension F K]
  {S : Type*} [Fintype S] {ι : K ≃ₐ[F] K}

local instance referenceLocalMeasurableSpace (v : HeightOneSpectrum (𝓞 K)) :
    MeasurableSpace (v.adicCompletion K) := borel (v.adicCompletion K)
local instance referenceLocalBorelSpace (v : HeightOneSpectrum (𝓞 K)) :
    BorelSpace (v.adicCompletion K) := ⟨rfl⟩


/-- The reference shift is exactly the reciprocal local rescaling of the
published profile, including every shell beyond the hard period. -/
theorem witnessFiniteProfile_referenceRescaling (D : PrimePairFamily ι S) (v : S → Place)
    (hQ : ∀ s, (Ideal.absNorm (D.prime (s, false)).asIdeal : ℝ) = Witness.residueCard (v s))
    (n₀ : S → ℤ) (x : SIntegerCRT.LocalProduct D.prime) :
    witnessFiniteProfile D v 0 (SIntegerCRT.referenceRescaling D n₀ x) = witnessFiniteProfile D v n₀ x := by
  rw [← witnessFiniteProfile_pairedCoordinates D v hQ, SIntegerCRT.pairedCoordinates_referenceRescaling]
  rfl

theorem witnessFiniteEnergy_referenceRescaling (D : PrimePairFamily ι S) (v : S → Place)
    (hQ : ∀ s, (Ideal.absNorm (D.prime (s, false)).asIdeal : ℝ) = Witness.residueCard (v s))
    (n₀ : S → ℤ) (x : SIntegerCRT.LocalProduct D.prime) :
    witnessFiniteEnergy D v 0 (SIntegerCRT.referenceRescaling D n₀ x) = witnessFiniteEnergy D v n₀ x :=
  congrArg (fun r => -Real.log r) (witnessFiniteProfile_referenceRescaling D v hQ n₀ x)

variable [IsTotallyComplex K]


theorem witnessSAdicWindow_referenceRescaling (hι : ι ≠ 1) (D : PrimePairFamily ι S)
    (v : S → Place)
    (hQ : ∀ s, (Ideal.absNorm (D.prime (s, false)).asIdeal : ℝ) = Witness.residueCard (v s))
    (n₀ : S → ℤ) (T : ℝ) :
    SIntegerCRT.semiLocalReferenceRescaling D n₀ ⁻¹' witnessSAdicWindow hι D v 0 T =
      witnessSAdicWindow hι D v n₀ T := by
  ext x
  change (True ∧ witnessFiniteProfile D v 0 (SIntegerCRT.referenceRescaling D n₀ x.2) ≠ 0) ∧
      RelativeUnits.relativeEnergy ι hι x.1+witnessFiniteEnergy D v 0 (SIntegerCRT.referenceRescaling D n₀ x.2) ≤ T ↔
    (True ∧ witnessFiniteProfile D v n₀ x.2 ≠ 0) ∧
      RelativeUnits.relativeEnergy ι hι x.1+witnessFiniteEnergy D v n₀ x.2 ≤ T
  rw [witnessFiniteProfile_referenceRescaling D v hQ, witnessFiniteEnergy_referenceRescaling D v hQ]

/-- The actual common window volume is independent of the chosen signed reference. -/
theorem witnessSAdicWindow_volume_reference (hι : ι ≠ 1) (D : PrimePairFamily ι S)
    (v : S → Place)
    (hQ : ∀ s, (Ideal.absNorm (D.prime (s, false)).asIdeal : ℝ) = Witness.residueCard (v s))
    (n₀ : S → ℤ) (T : ℝ) :
    SIntegerCRT.semiLocalHaar D.prime (witnessSAdicWindow hι D v n₀ T) =
      SIntegerCRT.semiLocalHaar D.prime (witnessSAdicWindow hι D v 0 T) := by
  rw [← witnessSAdicWindow_referenceRescaling hι D v hQ n₀ T]
  exact (SIntegerCRT.semiLocalReferenceRescaling_measurePreserving D n₀).measure_preimage
    (measurableSet_supportedWindow (witnessSAdicSupport_measurable D v 0)
      (witnessSAdicEnergy_continuous hι D v 0).measurable T).nullMeasurableSet

end UnitDistance.BinaryTower.ProfileSix.SIntegerCRT
