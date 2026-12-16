-- Specialized from UnitDistance.MixedTower.Geometry.SIntegerMixedCoordinates (see lean/NOTICE).
-- Adapted from UnitDistance.Sqrt241.Geometry.SIntegerMixedCoordinates (see lean/NOTICE).
module

public import UnitDistance.SIntegerMixedCoordinates
public import UnitDistance.BinaryTower.ProfileSix.Geometry.SIntegerReferenceRescaling
public import UnitDistance.BinaryTower.ProfileSix.Geometry.TensorMixedCoordinates
public import UnitDistance.BinaryTower.ProfileSix.Geometry.RelativeFieldEnergy
public import UnitDistance.BinaryTower.ProfileSix.Geometry.SIntegerPairedCoordinates
public import UnitDistance.BinaryTower.ProfileSix.Geometry.SIntegerWitnessProfile
public import UnitDistance.BinaryTower.ProfileSix.Geometry.SIntegerWitnessWindow
public import UnitDistance.BinaryTower.ProfileSix.Geometry.TensorFiniteProfiles
public import UnitDistance.BinaryTower.ProfileSix.Witness
public import UnitDistance.BinaryTower.ProfileSix.Geometry.Balls

@[expose] public section
set_option backward.privateInPublic true

/-! Copy of `UnitDistance.SIntegerMixedCoordinates` for the witness `UnitDistance.BinaryTower.ProfileSix.Witness`:
only its witness-dependent declarations, moved to `UnitDistance.BinaryTower.ProfileSix`;
generic declarations are used from the original. -/
set_option autoImplicit false


/-! # Exact actual-field coordinates for the common mixed overlap window -/

noncomputable section
set_option synthInstance.maxSize 512
open Set MeasureTheory NumberField IsDedekindDomain
open scoped Classical BigOperators nonZeroDivisors

namespace UnitDistance.BinaryTower.ProfileSix.SIntegerCRT
open UnitDistance.RelativeIdealCosets UnitDistance.RelativeUnits UnitDistance.Local.ValuedHaar UnitDistance.Witness

variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] [Algebra.IsQuadraticExtension F K] [IsTotallyComplex K]
  {S : Type*} [Fintype S] {ι : K ≃ₐ[F] K}

local instance mixedLocalMeasurableSpace (v : HeightOneSpectrum (𝓞 K)) :
    MeasurableSpace (v.adicCompletion K) := borel (v.adicCompletion K)
local instance mixedLocalBorelSpace (v : HeightOneSpectrum (𝓞 K)) :
    BorelSpace (v.adicCompletion K) := ⟨rfl⟩


theorem witnessMixedCoordinates_support (hι : ι ≠ 1) (D : PrimePairFamily ι S)
    (v : S → Place)
    (hQ : ∀ s, (Ideal.absNorm (D.prime (s, false)).asIdeal : ℝ) = BinaryTower.ProfileSix.Witness.residueCard (v s))
    (x : EuclideanIdeal.Space K × SIntegerCRT.LocalProduct D.prime) :
    SIntegerCRT.witnessMixedCoordinates hι D x ∈ BinaryTower.ProfileSix.Witness.mixedPositionSupport v (SIntegerCRT.witnessPairHaar D)
        (witnessPairBallSystem D v hQ) ↔ x ∈ witnessSAdicSupport D v 0 := by
  change BinaryTower.ProfileSix.Witness.tensorFiniteProfile v (SIntegerCRT.witnessPairHaar D) (witnessPairBallSystem D v hQ)
      (SIntegerCRT.pairedCoordinates D x.2) ≠ 0 ↔ True ∧ witnessFiniteProfile D v 0 x.2 ≠ 0
  rw [witnessFiniteProfile_pairedCoordinates D v hQ]
  simp

/-- On its literal support, the finite negative logarithm is the sum of
the actual local shell energies used in the independent endpoint law. -/
theorem witnessMixedCoordinates_energy (hι : ι ≠ 1) (D : PrimePairFamily ι S)
    (v : S → Place)
    (hQ : ∀ s, (Ideal.absNorm (D.prime (s, false)).asIdeal : ℝ) = BinaryTower.ProfileSix.Witness.residueCard (v s))
    {x : EuclideanIdeal.Space K × SIntegerCRT.LocalProduct D.prime}
    (hx : x ∈ witnessSAdicSupport D v 0) :
    BinaryTower.ProfileSix.Witness.mixedPositionEnergy v (SIntegerCRT.witnessPairHaar D) (witnessPairBallSystem D v hQ)
      (SIntegerCRT.witnessMixedCoordinates hι D x) = witnessSAdicEnergy hι D v 0 x := by
  have hn : BinaryTower.ProfileSix.Witness.tensorFiniteProfile v (SIntegerCRT.witnessPairHaar D) (witnessPairBallSystem D v hQ)
      (SIntegerCRT.pairedCoordinates D x.2) ≠ 0 := by
    rw [witnessFiniteProfile_pairedCoordinates D v hQ]
    exact hx.2
  have ht := Finset.prod_ne_zero_iff.mp hn
  change BinaryTower.ProfileSix.RelativeUnits.relativeEnergy ι hι x.1 + ∑ s, -Real.log
      (BinaryTower.ProfileSix.Witness.localShellProfile (v s) (witnessPairBallSystem D v hQ s) (SIntegerCRT.pairedCoordinates D x.2 s)) =
    BinaryTower.ProfileSix.RelativeUnits.relativeEnergy ι hι x.1 + -Real.log (witnessFiniteProfile D v 0 x.2)
  rw [← witnessFiniteProfile_pairedCoordinates D v hQ, BinaryTower.ProfileSix.Witness.tensorFiniteProfile,
    Real.log_prod ht, Finset.sum_neg_distrib]

/-- The same common supported sum-energy window occurs in the arithmetic
geometry and in the mixed overlap concentration theorem. -/
theorem witnessMixedCoordinates_window (hι : ι ≠ 1) (D : PrimePairFamily ι S)
    (v : S → Place)
    (hQ : ∀ s, (Ideal.absNorm (D.prime (s, false)).asIdeal : ℝ) = BinaryTower.ProfileSix.Witness.residueCard (v s))
    (T : ℝ) :
    SIntegerCRT.witnessMixedCoordinates hι D ⁻¹'
      supportedWindow (BinaryTower.ProfileSix.Witness.mixedPositionSupport v (SIntegerCRT.witnessPairHaar D) (witnessPairBallSystem D v hQ))
        (BinaryTower.ProfileSix.Witness.mixedPositionEnergy v (SIntegerCRT.witnessPairHaar D) (witnessPairBallSystem D v hQ)) T =
      witnessSAdicWindow hι D v 0 T := by
  ext x
  change (_ ∧ _ ≤ T) ↔ (x ∈ witnessSAdicSupport D v 0 ∧ _ ≤ T)
  rw [witnessMixedCoordinates_support hι D v hQ x]
  apply and_congr_right
  intro hx
  rw [witnessMixedCoordinates_energy hι D v hQ hx]


end UnitDistance.BinaryTower.ProfileSix.SIntegerCRT
