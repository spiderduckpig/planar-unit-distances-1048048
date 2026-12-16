module

public import UnitDistance.MixedTower.Relations.Character
public import UnitDistance.BinaryTower.DirectPrimes

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

/-! A principal generator for an odd power of a chosen prime has a
nonsquare valuation there. The inertia argument of MixedTower.Relations.Character
therefore applies without requiring class number one. -/

noncomputable section
open WithZero NumberField IsDedekindDomain
open scoped NumberField
open UnitDistance.MixedTower.Relations

namespace UnitDistance.BinaryTower.DirectRelations

open scoped nonZeroDivisors
open ClassFieldTower.Martinet.Shafarevich ClassFieldTower.Sawin
open UnitDistance.Sqrt241.Relation UnitDistance.Sqrt241.Tower
open AlgebraicNumberTheory.Valuations

variable (B : Type) [Field B] [NumberField B]

theorem ramified_of_odd (a : B) (ha : ¬ IsSquare a)
    (v : HeightOneSpectrum (𝓞 B)) (hv : ¬IsSquare (v.valuation B a)) :
    ¬ ∀ σ : finitePlaceAbsoluteInertiaSubgroup B v,
      sqrtCharacter a ha (finitePlaceAbsoluteDecompositionInclusion B v σ.1) = 1 := by
  intro h
  let E := (sqrtField a ha).toIntermediateField
  have : IsGalois B E := (sqrtField a ha).isGalois
  have : NumberField E := NumberField.of_module_finite B E
  have hu := chosenFinitePlaceIsUnramified_of_absoluteInertiaFixes B E v (by
    intro σ x
    have he := (quadraticAbsoluteCharacter_eq_one_iff B (sqrtField a ha)
      (sqrtField_finrank a ha) _).mp (h σ)
    have he' := AlgEquiv.restrictNormal_commutes
      (σ.1.1 : Gal(AlgebraicClosure B/B)) E x
    change (AlgEquiv.restrictNormalHom (F := B) (K₁ := AlgebraicClosure B) E σ.1.1) = 1 at he
    change (σ.1.1 : Gal(AlgebraicClosure B/B)).restrictNormal E = 1 at he
    rw [he] at he'
    exact he'.symm)
  obtain ⟨w,hw⟩ := exists_heightOneSpectrum_liesOver (L := E) v
  have hb : finitePlaceBelow (K := B) w = v :=
    HeightOneSpectrum.ext (w.asIdeal.over_def v.asIdeal).symm
  have : Algebra.IsUnramifiedAt (𝓞 B) w.asIdeal :=
    isUnramifiedAt_at_finitePlaceAbove_of_chosenFinitePlaceIsUnramified v w hb hu
  exact hv (isSquare_valuation_of_isUnramifiedAt v w a (sqrtGenerator a ha)
    (sqrtGenerator_sq a ha))

end UnitDistance.BinaryTower.DirectRelations
