module

public import UnitDistance.MixedTower.Layers.Localization

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

noncomputable section
open NumberField IsDedekindDomain UnitDistance.NumberFieldAnalysis
open scoped Classical
namespace UnitDistance.MixedTower.Layers

variable {B K : Type} [Field B] [NumberField B] [Field K] [NumberField K] [Algebra B K]

open scoped Pointwise ValuativeRel NNReal
open HilbertRamification AlgebraicNumberTheory.Valuations
open LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField
open RamificationTheory.LocalField
open RamificationTheory.HilbertRamification.Higher

namespace Localization
variable [IsGalois B K]
variable (v : Place B) (w : AbsoluteValueExtension (HeightOneSpectrum.adicAbv B v) K)

local notation "aB" => HeightOneSpectrum.adicAbv B v
local notation "F" => ChosenFinitePlaceBaseCompletion v
local notation "E" => LocalizedCompletion aB w
local notation "W" => finitePlaceExtensionCentre v w

local instance sep : Algebra.IsSeparable F E := (galois v w).to_isSeparable

local instance intAlg : Algebra 𝒪[F] E :=
  ((algebraMap F E).comp (algebraMap 𝒪[F] F)).toAlgebra

set_option quotPrecheck false
local notation "R" => (chosenLocalExtensionCompleteDVF F E).valuationSubring
local notation "V" => (chosenLocalExtensionCompleteDVF F E).valuation.valuationSubring

set_option quotPrecheck true
theorem integer_iff (x : E) : x ∈ V ↔ IsIntegral 𝒪[F] x := by
  have := chosenLocalExtensionCompleteDVF_isIntegralClosure F E
  change _ ↔ IsIntegral (localCompleteDVF F).valuationSubring x
  rw [IsIntegralClosure.isIntegral_iff (A := R)]
  exact ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.property⟩

theorem fieldEquiv_mem (x : E) :
    x ∈ V ↔ fieldEquiv v w x ∈ (W).adicCompletionIntegers K := by
  letI : Valued E ℝ≥0 :=
    localizedCompletionFinitePlaceValued aB w (HeightOneSpectrum.isNonarchimedean_adicAbv B v)
  letI : ValuativeRel E :=
    localizedCompletionFinitePlaceValuativeRel aB w (HeightOneSpectrum.isNonarchimedean_adicAbv B v)
  have hc : (ValuativeRel.valuation E).integer = (integralClosure 𝒪[F] E).toSubring :=
    localizedCompletion_integerRing_eq_integralClosure aB w (RayClass.adicAbv_isNontrivial v)
      (HeightOneSpectrum.isNonarchimedean_adicAbv B v)
  rw [integer_iff]
  change x ∈ (integralClosure 𝒪[F] E).toSubring ↔ _
  rw [← hc]
  change x ∈ 𝒪[E] ↔
    finitePlaceExtensionAdicCompletionRingEquiv v w
      (localizedCompletionEquivCompletion aB (RayClass.adicAbv_isNontrivial v) w x) ∈
        (W).adicCompletionIntegers K
  rw [finitePlaceExtensionAdicCompletionRingEquiv_mem_integers_iff,
    mem_absoluteValueCompletionIntegers_iff,localizedCompletion_mem_integers_iff_norm_le_one
      aB w (HeightOneSpectrum.isNonarchimedean_adicAbv B v) x]
  rfl

def integerEquiv : R ≃+* (W).adicCompletionIntegers K :=
  RingEquiv.restrict (fieldEquiv v w) (V).toSubring ((W).adicCompletionIntegers K).toSubring
    (fieldEquiv_mem v w)

theorem ofGlobal_coe (x : 𝓞 K) : (ofGlobal (integerEquiv v w) x : E) = embed v w x := by
  apply (fieldEquiv v w).injective
  have he := congrArg Subtype.val ((integerEquiv v w).apply_symm_apply
    (algebraMap (𝓞 K) ((W).adicCompletionIntegers K) x))
  rw [fieldEquiv_apply]
  exact he

def prime : PrimeFiber B K v :=
  ⟨W,finitePlaceBelow_finitePlaceExtensionCentre v w⟩

local notation "uniq" => chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension F E

def comparison : Comparison B (prime v w).1 R Gal(E/F) where
  j := ofGlobal (integerEquiv v w)
  mem := ofGlobal_mem _
  dense := ofGlobal_dense _
  f := restrict v w
  inj := restrict_inj v w
  cover := restrict_cover v w
  action := valuationSubringAutOfUniqueExtension uniq
  compatible σ x := by
    apply Subtype.ext
    change (ofGlobal (integerEquiv v w) _ : E) = σ (ofGlobal (integerEquiv v w) x : E)
    rw [ofGlobal_coe,ofGlobal_coe]
    exact restrict_commutes v w σ x


open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension

theorem residue_separable (L M : Type) [Field L] [Field M] [Algebra L M]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [FiniteDimensional L M] [IsGalois L M] :
    Algebra.IsSeparable (localCompleteDVF L).toDVF.residueField
      (chosenLocalExtensionCompleteDVF L M).toDVF.residueField := by
  let base := (localCompleteDVF L).toDVF
  let target := (chosenLocalExtensionCompleteDVF L M).toDVF
  let : Finite (localCompleteDVF L).residueField := by
    change Finite 𝓀[L]
    infer_instance
  let : Module.Finite base.valuationSubring target.valuationSubring :=
    chosenLocalExtensionCompleteDVF_valuationSubring_moduleFinite L M
  let : FiniteDimensional base.residueField target.residueField :=
    residueField_finiteDimensional_of_moduleFinite_dvf (base := base) (target := target)
  infer_instance

theorem different {q : Bool} (b : Local.LocalBounds F E q) (Q : PrimeFiber B K v) :
    ¬ Q.1.asIdeal ^ ((if q then 4454 else 1102 : ℕ) + 1) ∣ differentIdeal (𝓞 B) (𝓞 K) := by
  have := residue_separable F E
  exact lift_bound uniq (prime v w) (comparison v w) rfl b Q

end Localization
end UnitDistance.MixedTower.Layers
