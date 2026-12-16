module

public import UnitDistance.BinaryTower.DirectOmit
public import UnitDistance.MixedTower.Relations.Stage

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

/-! Apply the inflation-range comparison of MixedTower.Relations.Stage
with the cardinality bound at all but one of the allowed places. -/

noncomputable section
open WithZero NumberField IsDedekindDomain
open scoped NumberField
open UnitDistance.MixedTower.Relations

namespace UnitDistance.BinaryTower.DirectRelations

open CategoryTheory
open scoped Topology
open ClassFieldTower.Cohomology ClassFieldTower.ProP ClassFieldTower.Sawin
open ClassFieldTower.Martinet.Shafarevich ProCGroups ProCGroups.ProC
open UnitDistance.Sqrt241.ProP UnitDistance.Sqrt241.Relation

variable (B : Type) [Field B] [NumberField B]
variable (S : Set (HeightOneSpectrum (𝓞 B)))

variable [IsTotallyComplex B]

theorem finite_range
    (Sf : Finset (HeightOneSpectrum (𝓞 B))) (hmem : ∀ v, v ∈ Sf ↔ v ∈ S)
    (hv : Sf.Nonempty)
    (hchar : PrescribedQuadraticInertia B S)
    (U : OpenNormalSubgroupInClass (FiniteGroupClass.pGroup 2) (Global B S)) :
    Nat.card (degreeTwoInflationRange (p := 2) U) ≤ 2 ^ (Sf.card - 1) := by
  let G : Type := (Global B S)
  let E : FiniteGaloisIntermediateField B (AlgebraicClosure B) := (proPOpenNormalStage B 2 S U.1).val
  have : NumberField E := NumberField.of_module_finite B E
  have : IsGalois B E.toIntermediateField := E.isGalois
  let hmu : (primitiveRoots ((2 : ℕ+) : ℕ) B).Nonempty :=
    ⟨-1, (mem_primitiveRoots (by decide : 0 < ((2 : ℕ+) : ℕ))).mpr
      (IsPrimitiveRoot.neg_one 0 (by decide))⟩
  let f := (finiteKummerCoefficientH2Map B E (2 : ℕ+) hmu).hom.toAddMonoidHom
  have hP : IsPGroup 2 Gal(E/B) := (proPOpenNormalStage B 2 S U.1).property.1
  have hfield := all_but_one B E Sf hv hmu hP
    (by
      intro v hv
      exact finitePExtension_chosenFinitePlaceIsUnramified B 2 S
        (proPOpenNormalStage B 2 S U.1) v
        (fun h => hv ((hmem v).mpr h)))
  have : Finite f.range := hfield.1
  let e : (G ⧸ (U.1 : Subgroup G)) ≃ₜ* Gal(E/B) :=
    proPOpenNormalQuotientContinuousEquivStage B 2 S U.1
  let he : continuousCohomologyZModPLifted 2 Gal(E/B) 2 ≃ₗ[ZMod 2]
      continuousCohomologyZModPLifted 2 (G ⧸ (U.1 : Subgroup G)) 2 :=
    continuousCohomologyZModPLiftedLinearEquiv e 2
  let dc : continuousCohomologyZModPLifted 2 Gal(E/B) 2 ≃+
      groupCohomology (Rep.trivial ℤ Gal(E/B) (ULift.{0} (ZMod 2))) 2 :=
    discreteContinuousH2AddEquiv (p := 2) (Q := Gal(E/B))
  let I : continuousCohomologyZModPLifted 2 (G ⧸ (U.1 : Subgroup G)) 2 →ₗ[ZMod 2]
      continuousCohomologyZModPLifted 2 G 2 :=
    (continuousCohomologyZModPMapLifted 2
      (OpenNormalSubgroupInClass.quotientProj U) 2).hom.toLinearMap
  have hMap (x : continuousCohomologyZModPLifted 2 Gal(E/B) 2) :
      I (he x) = (continuousCohomologyZModPMapLifted 2
        (proPOpenNormalStageRestriction B 2 S U.1) 2).hom x := by
    let eHom : (G ⧸ (U.1 : Subgroup G)) →ₜ* Gal(E/B) := e
    have hDef : eHom.comp (OpenNormalSubgroupInClass.quotientProj U) =
        proPOpenNormalStageRestriction B 2 S U.1 := by rfl
    have h := continuousCohomologyZModPMapLifted_comp 2 eHom
      (OpenNormalSubgroupInClass.quotientProj U) 2
    rw [hDef] at h
    exact (ConcreteCategory.congr_hom h x).symm
  let g := I.rangeRestrict.toAddMonoidHom.comp
    (he.toAddEquiv.toAddMonoidHom.comp dc.symm.toAddMonoidHom)
  have hg : Function.Surjective g :=
    I.surjective_rangeRestrict.comp (he.surjective.comp dc.symm.surjective)
  have hker : f.ker ≤ g.ker := by
    intro x hx
    have hc : (finiteKummerContinuousH2Map B (2 : ℕ+) E hmu) (dc.symm x) = 0 := by
      change f (dc (dc.symm x)) = 0
      exact (congrArg f (dc.apply_symm_apply x)).trans hx
    have hzero := finiteKummerContinuousH2Map_ker_le_proPStageInflation_ker B S hchar
      U.1 hmu hc
    apply Subtype.ext
    change I (he (dc.symm x)) = 0
    exact (hMap _).trans hzero
  have hcard : Nat.card I.range ≤ Nat.card f.range :=
    natCard_le_range_of_ker_le f g hker hg
  exact hcard.trans hfield.2

theorem rank_le (Sf : Finset (HeightOneSpectrum (𝓞 B))) (hmem : ∀ v, v ∈ Sf ↔ v ∈ S)
    (hv : Sf.Nonempty)
    (hchar : PrescribedQuadraticInertia B S) :
    FiniteDimensional (ZMod 2) (continuousCohomologyZModPLifted 2 (Global B S) 2) ∧
      Module.finrank (ZMod 2) (continuousCohomologyZModPLifted 2 (Global B S) 2) ≤ Sf.card - 1 :=
  finiteDimensional_and_finrank_degree_two_le_of_inflationRange_natCard (Sf.card - 1)
    (has_basis B S) (finite_range B S Sf hmem hv hchar)

end UnitDistance.BinaryTower.DirectRelations
