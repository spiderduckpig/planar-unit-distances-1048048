-- Specialized from UnitDistance.MixedTower.Geometry.SIntegerWitnessProfile (see lean/NOTICE).
-- Adapted from UnitDistance.Sqrt241.Geometry.SIntegerWitnessProfile (see lean/NOTICE).
module

public import UnitDistance.SIntegerWitnessProfile
public import UnitDistance.BinaryTower.ProfileDirect.Geometry.LocalOneDimensionalProfiles
public import UnitDistance.SIntegerLocalMeasure
public import UnitDistance.RelativeIdealCosetsFamily
public import UnitDistance.BinaryTower.ProfileDirect.Geometry.Balls
public import UnitDistance.BinaryTower.ProfileDirect.Geometry.TensorFiniteProfiles
public import UnitDistance.BinaryTower.ProfileDirect.Witness

@[expose] public section
set_option backward.privateInPublic true

/-! Copy of `UnitDistance.SIntegerWitnessProfile` for the witness `UnitDistance.BinaryTower.ProfileDirect.Witness`:
only its witness-dependent declarations, moved to `UnitDistance.BinaryTower.ProfileDirect`;
generic declarations are used from the original. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000


/-!
# Literal witness profiles on the selected number-field completions

Each prime keeps its actual completion. The two factors of a conjugate pair
are joined by equality of their residue cardinalities, already proved from
the ideal-quotient isomorphism. Arbitrary signed reference rescalings preserve
the exact p-mass and the actual period ideal norm.
-/

noncomputable section
open Set MeasureTheory NumberField IsDedekindDomain
open scoped Classical BigOperators nonZeroDivisors

namespace UnitDistance.BinaryTower.ProfileDirect.SIntegerCRT
open UnitDistance.RelativeIdealCosets

variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] [Algebra.IsQuadraticExtension F K]
  {S : Type*} [Fintype S] {ι : K ≃ₐ[F] K}

local instance witnessLocalMeasurableSpace (P : S × Bool → HeightOneSpectrum (𝓞 K)) (t : S × Bool) :
    MeasurableSpace ((P t).adicCompletion K) := borel ((P t).adicCompletion K)
local instance witnessLocalBorelSpace (P : S × Bool → HeightOneSpectrum (𝓞 K)) (t : S × Bool) :
    BorelSpace ((P t).adicCompletion K) := ⟨rfl⟩


/-- The profile's two base radii after reciprocal reference rescaling. -/
def witnessRadius (v : S → Place) (n₀ : S → ℤ) (t : S × Bool) : ℤ :=
  if t.2 then Witness.periodPower (v t.1) - n₀ t.1 else n₀ t.1

/-- The exponents of the literal period ideal are the negatives of the radii. -/
def witnessPeriodExponent (v : S → Place) (n₀ : S → ℤ) (t : S × Bool) : ℤ :=
  -witnessRadius v n₀ t


/-- The second coordinate has been transported to the first completion by the
field involution. Both coordinates now enter a single shell matrix. -/
def witnessPairFactor (D : PrimePairFamily ι S) (v : S → Place) (s : S) :
    (D.prime (s,false)).adicCompletion K × (D.prime (s,false)).adicCompletion K → ℝ :=
  (Local.ValuedHaar.ballSystem _).shellProfile (Witness.periodPower (v s))
    (Finset.range 2 ×ˢ Finset.range 2) (Witness.shellWeightNat (v s))

def witnessFiniteProfile (D : PrimePairFamily ι S) (v : S → Place) (n₀ : S → ℤ)
    (x : SIntegerCRT.LocalProduct D.prime) : ℝ :=
  ∏ s, witnessPairFactor D v s (scaled D n₀ x s)

def witnessFiniteWeight (D : PrimePairFamily ι S) (v : S → Place) (n₀ : S → ℤ)
    (x : SIntegerCRT.LocalProduct D.prime) : ℝ :=
  ∏ s, witnessPairFactor D v s (scaled D n₀ x s) ^ Witness.p

omit [NumberField F] [Algebra.IsQuadraticExtension F K] [Fintype S] in
theorem witnessPairFactor_nonneg (D : PrimePairFamily ι S) (v : S → Place) (s : S)
    (x : (D.prime (s,false)).adicCompletion K × (D.prime (s,false)).adicCompletion K) :
    0 ≤ witnessPairFactor D v s x :=
  Local.BallSystem.shellProfile_nonneg _ _ _ _ (fun ij _ => Witness.shellWeightNat_nonneg _ ij) x

theorem witnessFiniteProfile_nonneg (D : PrimePairFamily ι S) (v : S → Place)
    (n₀ : S → ℤ) (x : SIntegerCRT.LocalProduct D.prime) : 0 ≤ witnessFiniteProfile D v n₀ x :=
  Finset.prod_nonneg (fun s _ => witnessPairFactor_nonneg D v s _)

theorem witnessFiniteWeight_eq_rpow (D : PrimePairFamily ι S) (v : S → Place)
    (n₀ : S → ℤ) (x : SIntegerCRT.LocalProduct D.prime) :
    witnessFiniteWeight D v n₀ x = witnessFiniteProfile D v n₀ x ^ Witness.p :=
  Real.finsetProd_rpow Finset.univ _ (fun s _ => witnessPairFactor_nonneg D v s _) _

theorem witnessFiniteWeight_nonneg (D : PrimePairFamily ι S) (v : S → Place)
    (n₀ : S → ℤ) (x : SIntegerCRT.LocalProduct D.prime) : 0 ≤ witnessFiniteWeight D v n₀ x := by
  rw [witnessFiniteWeight_eq_rpow]
  exact Real.rpow_nonneg (witnessFiniteProfile_nonneg D v n₀ x) _

omit [NumberField F] [Algebra.IsQuadraticExtension F K] [Fintype S] in
theorem witnessPairFactor_locallyConstant (D : PrimePairFamily ι S) (v : S → Place)
    (s : S) : IsLocallyConstant (witnessPairFactor D v s) :=
  Local.BallSystem.shellProfile_locallyConstant _ (Local.ValuedHaar.ball_clopen _) _ _ _

theorem witnessFiniteProfile_locallyConstant (D : PrimePairFamily ι S) (v : S → Place)
    (n₀ : S → ℤ) : IsLocallyConstant (witnessFiniteProfile D v n₀) := by
  unfold witnessFiniteProfile
  generalize (Finset.univ : Finset S) = I
  induction I using Finset.induction_on with
  | empty =>
    apply IsLocallyConstant.of_constant
    intro x y
    simp
  | @insert s I hs ih =>
    simp only [Finset.prod_insert hs]
    exact ((witnessPairFactor_locallyConstant D v s).comp_continuous
      ((continuous_apply s).comp (scaledHomeomorph D n₀).continuous)).mul ih

theorem witnessFiniteProfile_measurable (D : PrimePairFamily ι S) (v : S → Place)
    (n₀ : S → ℤ) : Measurable (witnessFiniteProfile D v n₀) :=
  (witnessFiniteProfile_locallyConstant D v n₀).continuous.measurable

theorem witness_residueCard (D : PrimePairFamily ι S) (v : S → Place)
    (hQ : ∀ s, (Ideal.absNorm (D.prime (s, false)).asIdeal : ℝ) = Witness.residueCard (v s))
    (t : S × Bool) :
    (Local.ValuedHaar.residueCard ((D.prime t).adicCompletion K) : ℝ) =
      Witness.residueCard (v t.1) := by
  rw [Local.AdicResidue.residueCard_eq_absNorm]
  rcases t with ⟨s, b⟩
  cases b
  · exact hQ s
  · rw [SIntegerCRT.primePair_norm]
    exact hQ s

/-- The actual completion ball system, with the selected witness's residue label. -/
def witnessPairBallSystem (D : PrimePairFamily ι S) (v : S → Place)
    (hQ : ∀ s, (Ideal.absNorm (D.prime (s, false)).asIdeal : ℝ) = Witness.residueCard (v s)) (s : S) :
    Local.BallSystem ((D.prime (s, false)).adicCompletion K)
      (Local.ValuedHaar.normalizedHaar ((D.prime (s, false)).adicCompletion K))
      (Witness.residueCard (v s)) where
  ball := Local.ValuedHaar.ball _
  mono := Local.ValuedHaar.ball_mono _
  measurable := Local.ValuedHaar.ball_measurable _
  volume a := by
    rw [Local.ValuedHaar.normalizedHaar_ball, witness_residueCard D v hQ (s, false)]


theorem witnessFiniteWeight_integrable (D : PrimePairFamily ι S) (v : S → Place)
    (hQ : ∀ s, (Ideal.absNorm (D.prime (s, false)).asIdeal : ℝ) = Witness.residueCard (v s))
    (n₀ : S → ℤ) : Integrable (witnessFiniteWeight D v n₀)
      (SIntegerCRT.localProductHaar D.prime) :=
  (scaled_preserving D n₀).integrable_comp_of_integrable
    (Witness.tensorFiniteWeight_integrable v _ (witnessPairBallSystem D v hQ))

/-- The reciprocal change of variables gives the same finite mass at every reference. -/
theorem witnessFiniteWeight_integral (D : PrimePairFamily ι S) (v : S → Place)
    (hQ : ∀ s, (Ideal.absNorm (D.prime (s, false)).asIdeal : ℝ) = Witness.residueCard (v s))
    (n₀ : S → ℤ) :
    (∫ x, witnessFiniteWeight D v n₀ x ∂SIntegerCRT.localProductHaar D.prime) =
      Witness.tensorFiniteMass v :=
  ((scaled_preserving D n₀).integral_comp
    (scaledHomeomorph D n₀).toMeasurableEquiv.measurableEmbedding
    (Witness.tensorFiniteWeight v _ (witnessPairBallSystem D v hQ))).trans
      (Witness.tensorFiniteWeight_integral v _ (witnessPairBallSystem D v hQ))

theorem witnessFiniteProfile_period (D : PrimePairFamily ι S) (v : S → Place)
    (n₀ : S → ℤ) {z : SIntegerCRT.LocalProduct D.prime}
    (hz : z ∈ SIntegerCRT.finitePeriod D.prime (witnessPeriodExponent v n₀))
    (x : SIntegerCRT.LocalProduct D.prime) :
    witnessFiniteProfile D v n₀ (x + z) = witnessFiniteProfile D v n₀ x := by
  unfold witnessFiniteProfile
  rw [map_add]
  apply Finset.prod_congr rfl
  intro s _
  apply Local.BallSystem.shellProfile_period
  apply scaled_period D n₀ s (Witness.periodPower (v s)) z
  · simpa [witnessPeriodExponent,witnessRadius] using hz (s,false)
  · simpa [witnessPeriodExponent,witnessRadius] using hz (s,true)

theorem witnessFiniteWeight_period (D : PrimePairFamily ι S) (v : S → Place)
    (n₀ : S → ℤ) {z : SIntegerCRT.LocalProduct D.prime}
    (hz : z ∈ SIntegerCRT.finitePeriod D.prime (witnessPeriodExponent v n₀)) (x : SIntegerCRT.LocalProduct D.prime) :
    witnessFiniteWeight D v n₀ (x + z) = witnessFiniteWeight D v n₀ x := by
  rw [witnessFiniteWeight_eq_rpow, witnessFiniteProfile_period D v n₀ hz,
    witnessFiniteWeight_eq_rpow]

/-- The exact period volume is unchanged by every reciprocal reference shift. -/
theorem witnessPeriod_volume (D : PrimePairFamily ι S) (v : S → Place)
    (hQ : ∀ s, (Ideal.absNorm (D.prime (s, false)).asIdeal : ℝ) = Witness.residueCard (v s))
    (n₀ : S → ℤ) :
    (SIntegerCRT.localProductHaar D.prime).real (SIntegerCRT.finitePeriod D.prime (witnessPeriodExponent v n₀)) =
      ∏ s, Witness.residueCard (v s) ^ Witness.periodPower (v s) := by
  rw [SIntegerCRT.finitePeriod_volume, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro s hs
  simp only [Fintype.prod_bool, witnessPeriodExponent, witnessRadius, Bool.false_eq_true,
    ↓reduceIte, neg_neg, SIntegerCRT.primePair_norm, hQ]
  rw [← zpow_add₀ (zero_lt_one.trans (Witness.residueCard_gt_one (v s))).ne',
    sub_add_cancel, zpow_natCast]

/-- The actual fractional period ideal, including all signed exponents, has
the norm forced by the displayed hard periods. -/
theorem witnessPeriod_norm (D : PrimePairFamily ι S) (v : S → Place)
    (hQ : ∀ s, (Ideal.absNorm (D.prime (s, false)).asIdeal : ℝ) = Witness.residueCard (v s))
    (n₀ : S → ℤ) :
    (FractionalIdeal.absNorm (SIntegerCRT.periodIdeal D.prime (witnessPeriodExponent v n₀)).val : ℝ) =
      (∏ s, Witness.residueCard (v s) ^ Witness.periodPower (v s))⁻¹ := by
  have hv := witnessPeriod_volume D v hQ n₀
  rw [SIntegerCRT.finitePeriod_volume_eq_inv_norm] at hv
  simpa only [inv_inv] using congrArg Inv.inv hv

end UnitDistance.BinaryTower.ProfileDirect.SIntegerCRT
