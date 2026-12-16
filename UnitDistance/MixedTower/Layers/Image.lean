module

public import UnitDistance.MixedTower.Layers.Adjoin
public import UnitDistance.MixedTower.Layers.LocalData
public import UnitDistance.Upstream.Yamaguchi.SawinTotallyRealTowers.UnramifiedProPRelationRank.Radical.FinitePlaceCyclotomicMuPKummerComparison
public import UnitDistance.Upstream.Yamaguchi.SawinTotallyRealTowers.UnramifiedProPRelationRank.Radical.LocalValuationKummerDual

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
open NumberField IsDedekindDomain UnitDistance.NumberFieldAnalysis
open scoped Classical
namespace UnitDistance.MixedTower.Layers

variable {B K : Type} [Field B] [NumberField B] [Field K] [NumberField K] [Algebra B K]

open HilbertRamification AlgebraicNumberTheory.Valuations
open ClassFieldTower.Martinet.Shafarevich
open RamificationTheory.LocalField
open scoped UnitDistance.MixedTower.Layers.Localization

variable [IsGalois B K]
variable (v : Place B) (w : Above K v)
theorem finite_equiv {F E L A : Type} [Field F] [Field E] [Field L] [Field A]
    [Algebra F E] [Algebra L A] [FiniteDimensional F E] (s : F ≃+* L) (u : E ≃+* A)
    (h : ∀ x, u (algebraMap F E x) = algebraMap L A (s x)) : FiniteDimensional L A := by
  let : Algebra F L := s.toRingHom.toAlgebra
  let : Algebra F A := ((algebraMap L A).comp s.toRingHom).toAlgebra
  let : IsScalarTower F L A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let e : E ≃ₐ[F] A := { u with commutes' := h }
  let : FiniteDimensional F A := Module.Finite.equiv e.toLinearEquiv
  exact Module.Finite.of_restrictScalars_finite F L A

local notation "aB" => HeightOneSpectrum.adicAbv B v
local notation "F" => ChosenFinitePlaceBaseCompletion v
local notation "E" => Completed v w
local notation "L" => v.adicCompletion B
local notation "Ω" => AlgebraicClosure L
local notation "s" => relativeFinitePlaceCompletionAlgEquiv v

namespace Adjoined
variable (j : K →ₐ[B] AlgebraicClosure B)

def field : IntermediateField L Ω :=
  IntermediateField.adjoin L
    (Set.range ((finitePlaceAlgebraicClosureEmbedding B v).comp j.toRingHom))

theorem exists_equiv :
    ∃ u : E ≃+* field v j, ∀ x, u (algebraMap F E x) =
      algebraMap L (field v j) (s x) := by
  let : FiniteDimensional F E := Localization.finite v w
  apply adjoin_equiv (s).toRingEquiv (Localization.embed v w)
    ((finitePlaceAlgebraicClosureEmbedding B v).comp j.toRingHom)
  · exact decompositionField_localization_adjoin_range_eq_top aB w
  intro g hg
  apply normal_range (k := B)
  intro x
  have hz : Localization.embed v w (algebraMap B K x) =
      algebraMap F E (algebraMap B F x) :=
    AbsoluteValue.toAlgebraicLocalization_algebraMap aB w.1 w.2 x
  change g (Localization.embed v w (algebraMap B K x)) =
    finitePlaceAlgebraicClosureEmbedding B v (j (algebraMap B K x))
  rw [hz, hg, j.commutes, finitePlaceAlgebraicClosureEmbedding_algebraMap]
  exact congrArg (algebraMap L Ω) ((s).commutes x)

def equiv : E ≃+* field v j := Classical.choose (exists_equiv v w j)

theorem equiv_algebraMap (x : F) :
    equiv v w j (algebraMap F E x) = algebraMap L (field v j) (s x) :=
  Classical.choose_spec (exists_equiv v w j) x

theorem finite : FiniteDimensional L (field v j) := by
  let w : Above K v := chosenFinitePlaceExtension v
  let : FiniteDimensional F (Completed v w) := Localization.finite v w
  exact finite_equiv (s).toRingEquiv (equiv v w j) (equiv_algebraMap v w j)

theorem galois : IsGalois L (field v j) := by
  let w : Above K v := chosenFinitePlaceExtension v
  let : IsGalois F (Completed v w) := Localization.galois v w
  exact IsGalois.of_equiv_equiv (f := (s).toRingEquiv) (g := equiv v w j)
    (RingHom.ext fun x => (equiv_algebraMap v w j x).symm)

end Adjoined
end UnitDistance.MixedTower.Layers
