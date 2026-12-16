module

public import UnitDistance.MixedTower.Layers.Hilbert
public import UnitDistance.MixedTower.Layers.Adic
public import UnitDistance.Upstream.Yamaguchi.ClassFieldTheory.AlgebraicNumberTheory.Completion.IntegerRingComparison
public import UnitDistance.ChosenPrimeInertia

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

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

scoped instance extAlg : Algebra B w.1.Completion :=
  AbsoluteValue.extensionCompletionAlgebra (K := B) w.1

scoped instance extSMul : SMul B w.1.Completion := (extAlg v w).toSMul

scoped instance compAlg : Algebra F w.1.Completion :=
  AbsoluteValue.completionAlgebra aB w.1 w.2

scoped instance finite : FiniteDimensional F E :=
  localizedCompletionModuleFinite aB (RayClass.adicAbv_isNontrivial v) w

scoped instance galois : IsGalois F E :=
  HilbertRamification.algebraicLocalization_isGalois aB w


theorem stabilizer :
    absoluteValueDecompositionGroup B w.1 = MulAction.stabilizer Gal(K/B) (W).asIdeal := by
  have hmap (σ : Gal(K/B)) (P : Ideal (𝓞 K)) :
      σ • P = Ideal.map (RingOfIntegers.mapRingHom σ.toRingHom) P := by
    rw [Ideal.pointwise_smul_def]
    congr 1
  have hconj (σ : Gal(K/B)) :
      (finitePlaceExtensionCentre v (absoluteValueExtensionConjugate aB w σ)).asIdeal =
        σ⁻¹ • (W).asIdeal := by
    rw [finitePlaceExtensionCentre_conjugate,finitePlaceEquiv_asIdeal,hmap]
    rfl
  ext σ
  rw [mem_absoluteValueDecompositionGroup_iff_extensionConjugate_eq
    aB (RayClass.adicAbv_isNontrivial v)]
  change _ ↔ σ • (W).asIdeal = _
  constructor
  · intro h
    have he := congrArg (fun w => (finitePlaceExtensionCentre v w).asIdeal) h
    rw [hconj] at he
    exact ((inv_smul_eq_iff).mp he).symm
  · intro h
    apply finitePlaceExtensionCentre_injective v
    apply HeightOneSpectrum.ext
    rw [hconj]
    exact inv_smul_eq_iff.mpr h.symm

def restrict : Gal(E/F) →* Gal(K/B) :=
  (absoluteValueDecompositionGroup B w.1).subtype.comp
    (decompositionGroupEquivAlgebraicLocalizationAut aB
      (RayClass.adicAbv_isNontrivial v) w).symm.toMonoidHom

theorem restrict_inj : Function.Injective (restrict v w) :=
  Subtype.val_injective.comp (decompositionGroupEquivAlgebraicLocalizationAut
    aB (RayClass.adicAbv_isNontrivial v) w).symm.injective

theorem restrict_cover (g : Gal(K/B)) (hg : g • (W).asIdeal = (W).asIdeal) :
    g ∈ Set.range (restrict v w) := by
  let e := decompositionGroupEquivAlgebraicLocalizationAut aB (RayClass.adicAbv_isNontrivial v) w
  let x : absoluteValueDecompositionGroup B w.1 := ⟨g,by rw [stabilizer]; exact hg⟩
  exact ⟨e x,congrArg Subtype.val (e.symm_apply_apply x)⟩

def embed : K →+* E := AbsoluteValue.toAlgebraicLocalization aB w.1 w.2

theorem restrict_commutes (τ : Gal(E/F)) (x : K) :
    embed v w (restrict v w τ x) = τ (embed v w x) := by
  let e := decompositionGroupEquivAlgebraicLocalizationAut aB (RayClass.adicAbv_isNontrivial v) w
  have h := localizationRamificationGroups_decompositionGroupEquiv_toLocalization
    aB (RayClass.adicAbv_isNontrivial v) w (e.symm τ) x
  rw [show decompositionGroupEquivAlgebraicLocalizationAut _ _ _ (e.symm τ)=τ from
    e.apply_symm_apply τ] at h
  exact h.symm

def fieldEquiv : E ≃+* (W).adicCompletion K :=
  (localizedCompletionEquivCompletion aB (RayClass.adicAbv_isNontrivial v) w).toRingEquiv.trans
    (finitePlaceExtensionAdicCompletionRingEquiv v w)

theorem fieldEquiv_apply (x : K) :
    fieldEquiv v w (embed v w x) = algebraMap K ((W).adicCompletion K) x := by
  exact finitePlaceExtensionAdicCompletionRingEquiv_toCompletion v w x

end Localization
end UnitDistance.MixedTower.Layers
