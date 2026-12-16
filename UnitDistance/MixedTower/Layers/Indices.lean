module

public import UnitDistance.MixedTower.Layers.Inertia
public import UnitDistance.MixedTower.Layers.Integer

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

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
local instance sep' : Algebra.IsSeparable F E := (galois v w).to_isSeparable

local notation "uniq" => chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension F E

theorem inertia_map :
    (localLowerRamificationGroup F E 0).map (restrict v w) =
      (W).asIdeal.inertia Gal(K/B) := by
  have := residue_separable F E
  apply (comparison v w).inertia_map
  intro σ
  have h := mem_lowerRamificationGroup_nat_iff uniq 0 σ
  rw [Nat.cast_zero] at h
  simp only [zero_add,pow_one] at h
  exact h

theorem upper_inertia_map :
    (localUpperRamificationGroup F E 0).map (restrict v w) =
      (W).asIdeal.inertia Gal(K/B) := by
  rw [Local.local_upper_zero,inertia_map]

theorem e (Q : PrimeFiber B K v) :
    Nat.card (localLowerRamificationGroup F E 0) = Q.1.asIdeal.ramificationIdx (𝓞 B) := by
  rw [← ramification (prime v w) Q]
  have h := Subgroup.card_map_of_injective (K := localLowerRamificationGroup F E 0) (restrict_inj v w)
  rw [inertia_map] at h
  exact h.symm

theorem ef (Q : PrimeFiber B K v) : Nat.card Gal(E/F) =
    Q.1.asIdeal.ramificationIdx (𝓞 B) * Q.1.asIdeal.inertiaDeg (𝓞 B) := by
  have h := Nat.card_congr (decompositionGroupEquivAlgebraicLocalizationAut aB
    (RayClass.adicAbv_isNontrivial v) w).toEquiv
  rw [stabilizer] at h
  exact h.symm.trans (decomposition (prime v w) Q)

theorem indices (a b : ℕ) (h₁ : Nat.card (localLowerRamificationGroup F E 0) = a)
    (h₂ : Nat.card Gal(E/F) = a*b) (Q : PrimeFiber B K v) :
    Q.1.asIdeal.ramificationIdx (𝓞 B) = a ∧ Q.1.asIdeal.inertiaDeg (𝓞 B) = b := by
  have he := (e v w Q).symm.trans h₁
  refine ⟨he,?_⟩
  have := Q.1.isPrime
  apply Nat.eq_of_mul_eq_mul_left (Ideal.ramificationIdx_pos Q.1.asIdeal (𝓞 B))
  rw [← ef v w Q,h₂,he]

theorem dyadic (i : Fin 4) (h : Local.LocalBounds F E (Groups.quaternion i))
    (h₂ : Nat.card Gal(E/F) = e₂ i * 8) (Q : PrimeFiber B K v) :
    Q.1.asIdeal.ramificationIdx (𝓞 B) = e₂ i ∧ Q.1.asIdeal.inertiaDeg (𝓞 B) = 8 :=
  indices v w _ _ h.inertia h₂ Q

end Localization
end UnitDistance.MixedTower.Layers
