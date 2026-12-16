-- Specialized from UnitDistance.MixedTower.Geometry.LocalOneDimensionalProfiles (see lean/NOTICE).
-- Adapted from UnitDistance.Sqrt241.Geometry.LocalOneDimensionalProfiles (see lean/NOTICE).
module

public import UnitDistance.SIntegerReferenceRescaling
public import UnitDistance.BinaryTower.ProfileSix.Geometry.TensorFiniteProfiles
public import UnitDistance.LocalShellEnergy

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-!
# Pairing the one-dimensional completions

Each reference rescaling is carried out after identifying the partner
completion by conjugation. The two coordinate scalings are reciprocal,
so their product preserves the normalized Haar measure.
-/

noncomputable section
open Set MeasureTheory NumberField IsDedekindDomain
open scoped Classical BigOperators nonZeroDivisors

namespace UnitDistance.BinaryTower.ProfileSix.SIntegerCRT
open UnitDistance.RelativeIdealCosets UnitDistance.RelativeCompletion
open UnitDistance.Local.ValuedHaar

variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] [Algebra.IsQuadraticExtension F K]
  {S : Type*} [Fintype S] {ι : K ≃ₐ[F] K}

local instance scaledMeasurableSpace (v : HeightOneSpectrum (𝓞 K)) :
    MeasurableSpace (v.adicCompletion K) := borel (v.adicCompletion K)
local instance scaledBorelSpace (v : HeightOneSpectrum (𝓞 K)) :
    BorelSpace (v.adicCompletion K) := ⟨rfl⟩

variable (D : PrimePairFamily ι S) (n₀ : S → ℤ)

def scaled : SIntegerCRT.LocalProduct D.prime ≃+ SIntegerCRT.PairedLocalProduct D :=
  (SIntegerCRT.pairedCoordinates D).trans (SIntegerCRT.pairedReferenceRescaling D n₀)

omit [Fintype S] in
theorem scaled_zero (x : SIntegerCRT.LocalProduct D.prime) :
    scaled D 0 x = SIntegerCRT.pairedCoordinates D x := by
  funext s
  let y := SIntegerCRT.pairedCoordinates D x s
  change (uniformizer _ ^ (0 : ℤ) * y.1, uniformizer _ ^ (-(0 : ℤ)) * y.2) = y
  simp

theorem scaled_reference (x : SIntegerCRT.LocalProduct D.prime) :
    scaled D 0 (SIntegerCRT.referenceRescaling D n₀ x) = scaled D n₀ x :=
  (scaled_zero D _).trans (SIntegerCRT.pairedCoordinates_referenceRescaling D n₀ x)

theorem scaled_preserving :
    MeasurePreserving (scaled D n₀) (SIntegerCRT.localProductHaar D.prime)
      (SIntegerCRT.pairedLocalHaar D) :=
  (SIntegerCRT.pairedReferenceRescaling_measurePreserving D n₀).comp
    (SIntegerCRT.pairedCoordinates_measurePreserving D)

def scaledHomeomorph : SIntegerCRT.LocalProduct D.prime ≃ₜ SIntegerCRT.PairedLocalProduct D where
  toEquiv := (scaled D n₀).toEquiv
  continuous_toFun := by
    refine Continuous.comp (g := SIntegerCRT.pairedReferenceRescaling D n₀) ?_
      (SIntegerCRT.pairedCoordinates_continuous D)
    apply continuous_pi
    intro s
    let L := (D.prime (s,false)).adicCompletion K
    exact ((uniformizerMul L (n₀ s)).continuous_toFun.comp (continuous_apply s).fst).prodMk
      ((uniformizerMul L (-n₀ s)).continuous_toFun.comp (continuous_apply s).snd)
  continuous_invFun := by
    refine (SIntegerCRT.pairedCoordinates_symm_continuous D).comp
      (f := (SIntegerCRT.pairedReferenceRescaling D n₀).symm) ?_
    apply continuous_pi
    intro s
    let L := (D.prime (s,false)).adicCompletion K
    exact ((uniformizerMul L (n₀ s)).continuous_invFun.comp (continuous_apply s).fst).prodMk
      ((uniformizerMul L (-n₀ s)).continuous_invFun.comp (continuous_apply s).snd)

omit [Fintype S] in
theorem scaled_period (s : S) (k : ℕ) (z : SIntegerCRT.LocalProduct D.prime)
    (ha : Valued.v (z (s,false)) ≤ WithZero.exp (n₀ s))
    (hb : Valued.v (z (s,true)) ≤ WithZero.exp (k - n₀ s)) :
    (scaled D n₀ z s).1 ∈ ball _ 0 ∧ (scaled D n₀ z s).2 ∈ ball _ k := by
  let L := (D.prime (s,false)).adicCompletion K
  let e := completionInvolution ι (D.prime (s,false)) (D.prime (s,true)) (D.partner s)
  constructor
  · change uniformizerMul L (n₀ s) (z (s,false)) ∈ ball _ 0
    rw [uniformizerMul_mem_ball,zero_add]
    change intValuation _ _ ≤ WithZero.exp _
    rwa [SIntegerCRT.canonical_intValuation_eq]
  · change uniformizerMul L (-n₀ s) (e.symm (z (s,true))) ∈ ball _ _
    rw [uniformizerMul_mem_ball,← sub_eq_add_neg]
    have he := completionInvolution_intValuation ι (D.prime (s,false)) (D.prime (s,true))
      (D.partner s) (e.symm (z (s,true)))
    change intValuation _ (e (e.symm _)) = _ at he
    rw [RingEquiv.apply_symm_apply] at he
    change intValuation L (e.symm (z (s,true))) ≤ _
    rw [← he,SIntegerCRT.canonical_intValuation_eq]
    exact hb

end UnitDistance.BinaryTower.ProfileSix.SIntegerCRT
