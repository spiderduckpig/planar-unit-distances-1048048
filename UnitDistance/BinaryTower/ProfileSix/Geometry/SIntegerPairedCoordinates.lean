-- Specialized from UnitDistance.MixedTower.Geometry.SIntegerPairedCoordinates (see lean/NOTICE).
-- Adapted from UnitDistance.Sqrt241.Geometry.SIntegerPairedCoordinates (see lean/NOTICE).
module

public import UnitDistance.SIntegerPairedCoordinates
public import UnitDistance.RelativeCompletionHaar
public import UnitDistance.BinaryTower.ProfileSix.Geometry.SIntegerWitnessProfile
public import UnitDistance.BinaryTower.ProfileSix.Geometry.LocalOneDimensionalProfiles
public import UnitDistance.BinaryTower.ProfileSix.Geometry.TensorFiniteProfiles
public import UnitDistance.BinaryTower.ProfileSix.Witness
public import UnitDistance.BinaryTower.ProfileSix.Geometry.Balls

@[expose] public section
set_option backward.privateInPublic true

/-! Copy of `UnitDistance.SIntegerPairedCoordinates` for the witness `UnitDistance.BinaryTower.ProfileSix.Witness`:
only its witness-dependent declarations, moved to `UnitDistance.BinaryTower.ProfileSix`;
generic declarations are used from the original. -/
set_option autoImplicit false


/-! # Haar-preserving paired coordinates on the actual selected completions -/

noncomputable section
open Set MeasureTheory NumberField IsDedekindDomain
open scoped Classical BigOperators nonZeroDivisors

namespace UnitDistance.BinaryTower.ProfileSix.SIntegerCRT
open UnitDistance.RelativeIdealCosets UnitDistance.RelativeCompletion

variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] [Algebra.IsQuadraticExtension F K]
  {S : Type*} [Fintype S] {ι : K ≃ₐ[F] K}

local instance pairedLocalMeasurableSpace (v : HeightOneSpectrum (𝓞 K)) :
    MeasurableSpace (v.adicCompletion K) := borel (v.adicCompletion K)
local instance pairedLocalBorelSpace (v : HeightOneSpectrum (𝓞 K)) :
    BorelSpace (v.adicCompletion K) := ⟨rfl⟩


/-- The actual reciprocal uniformizer/unit steps in each first completion. -/
def witnessPairSteps (D : PrimePairFamily ι S) (v : S → Place)
    (hQ : ∀ s, (Ideal.absNorm (D.prime (s, false)).asIdeal : ℝ) = Witness.residueCard (v s)) (s : S) :
    (witnessPairBallSystem D v hQ s).ReciprocalSteps
      (Local.ValuedHaar.ValuationOneUnits ((D.prime (s, false)).adicCompletion K)) where
  step := (Local.ValuedHaar.reciprocalSteps ((D.prime (s, false)).adicCompletion K)).step
  fst_mem := (Local.ValuedHaar.reciprocalSteps ((D.prime (s, false)).adicCompletion K)).fst_mem
  snd_mem := (Local.ValuedHaar.reciprocalSteps ((D.prime (s, false)).adicCompletion K)).snd_mem

/-- Exact equality with the tensor profile used by the finite overlap laws. -/
theorem witnessFiniteProfile_pairedCoordinates (D : PrimePairFamily ι S) (v : S → Place)
    (hQ : ∀ s, (Ideal.absNorm (D.prime (s, false)).asIdeal : ℝ) = Witness.residueCard (v s))
    (x : SIntegerCRT.LocalProduct D.prime) :
    Witness.tensorFiniteProfile v
      (fun s => Local.ValuedHaar.normalizedHaar ((D.prime (s, false)).adicCompletion K))
      (witnessPairBallSystem D v hQ) (SIntegerCRT.pairedCoordinates D x) = witnessFiniteProfile D v 0 x := by
  unfold witnessFiniteProfile
  rw [scaled_zero]
  rfl

end UnitDistance.BinaryTower.ProfileSix.SIntegerCRT
