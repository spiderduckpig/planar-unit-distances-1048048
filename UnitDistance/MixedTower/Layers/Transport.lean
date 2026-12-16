module

public import UnitDistance.MixedTower.Layers.Image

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

namespace Adjoined
section Abstract

variable {F E L A : Type} [Field F] [Field E] [Field L] [Field A]
  [Algebra F E] [Algebra L A] [FiniteDimensional F E] [FiniteDimensional L A]
  [IsGalois F E] [IsGalois L A] [ValuativeRel F] [ValuativeRel L]
  [TopologicalSpace F] [TopologicalSpace L]
  [IsNonarchimedeanLocalField F] [IsNonarchimedeanLocalField L]

theorem sizes (σ : F ≃+* L) (τ : E ≃+* A)
    (he : ∀ x, τ (algebraMap F E x) = algebraMap L A (σ x))
    (hv : ∀ x, ValuativeRel.valuation F x ≤ 1 ↔ ValuativeRel.valuation L (σ x) ≤ 1) :
    Nat.card Gal(E/F) = Nat.card Gal(A/L) ∧
    Nat.card (localLowerRamificationGroup F E 0) =
      Nat.card (localLowerRamificationGroup L A 0) := by
  let : Algebra F A := ((algebraMap L A).comp σ.toRingHom).toAlgebra
  let e : E ≃ₐ[F] A := { τ with commutes' := he }
  let : FiniteDimensional F A := Module.Finite.equiv e.toLinearEquiv
  let : IsGalois F A := IsGalois.of_algEquiv e
  let u := AlgEquiv.autCongr e
  let v := galoisGroupEquivOfBaseRingEquiv F L A σ (fun _ => rfl)
  refine ⟨Nat.card_congr (u.trans v).toEquiv,?_⟩
  rw [← Local.local_upper_zero,← Local.local_upper_zero L,
    ← localUpperRamificationGroup_map_baseRingEquiv F L A σ (fun _ => rfl) hv,
    Subgroup.card_map_of_injective v.injective,
    ← localUpperRamificationGroup_map_autCongr F E A e,
    Subgroup.card_map_of_injective u.injective]

end Abstract

variable (v : Place B)

local notation "F" => ChosenFinitePlaceBaseCompletion v
local notation "L" => v.adicCompletion B
local notation "s" => relativeFinitePlaceCompletionRingEquiv v

local instance valuation : ValuativeRel L := finitePlaceAdicCompletionValuativeRel B v
local instance nonarch : IsNonarchimedeanLocalField L :=
  finitePlaceAdicCompletionIsNonarchimedeanLocalField B v

theorem valuation_le (x : F) :
    ValuativeRel.valuation F x ≤ 1 ↔ ValuativeRel.valuation L (s x) ≤ 1 := by
  have h : Isometry s := relativeFinitePlaceCompletionRingHom_isometry v
  refine Local.valuation_le_one_iff_of_continuous (s) h.continuous ?_ x
  apply h.isEmbedding.continuous_iff.mpr
  simp only [Function.comp_def, RingEquiv.apply_symm_apply]
  exact continuous_id

variable [IsGalois B K] (j : K →ₐ[B] AlgebraicClosure B)
local notation "A" => field v j
local instance fin : FiniteDimensional L A := finite v j
local instance gal : IsGalois L A := galois v j

section
variable (w : Above K v)
local notation "E" => Completed v w
local instance sep : Algebra.IsSeparable F E := (Localization.galois v w).to_isSeparable

theorem orders : Nat.card Gal(E/F) = Nat.card Gal(A/L) ∧
    Nat.card (localLowerRamificationGroup F E 0) =
      Nat.card (localLowerRamificationGroup L A 0) := by
  let : FiniteDimensional F E := Localization.finite v w
  let : IsGalois F E := Localization.galois v w
  exact sizes (s) (equiv v w j) (equiv_algebraMap v w j) (valuation_le v)

theorem bounds {q : Bool} (h : Local.LocalBounds L A q) : Local.LocalBounds F E q := by
  let : FiniteDimensional F E := Localization.finite v w
  let : IsGalois F E := Localization.galois v w
  apply h.transport (s).symm (equiv v w j).symm
  · intro x
    apply (equiv v w j).injective
    rw [RingEquiv.apply_symm_apply, equiv_algebraMap]
    exact congrArg (algebraMap L A) ((s).apply_symm_apply x).symm
  · intro x
    rw [valuation_le v, RingEquiv.apply_symm_apply]
end

theorem localDyadic (i : Fin 4)
    (h : Local.LocalBounds L A (Groups.quaternion i)) (hn : Nat.card Gal(A/L) = e₂ i * 8) :
    ∃ w : Above K v, LocalDyadic v w i := by
  let w : Above K v := chosenFinitePlaceExtension v
  exact ⟨w, bounds v j w h, (orders v j w).1.trans hn⟩

theorem localType (e f : ℕ) (h : Nat.card (localLowerRamificationGroup L A 0) = e)
    (hn : Nat.card Gal(A/L) = e*f) : ∃ w : Above K v, LocalType v w e f := by
  let w : Above K v := chosenFinitePlaceExtension v
  exact ⟨w, (orders v j w).2.trans h, (orders v j w).1.trans hn⟩

theorem localInertia (e : ℕ) (h : Nat.card (localLowerRamificationGroup L A 0) = e) :
    ∃ w : Above K v, LocalInertia v w e := by
  let w : Above K v := chosenFinitePlaceExtension v
  exact ⟨w, (orders v j w).2.trans h⟩

end Adjoined
end UnitDistance.MixedTower.Layers
