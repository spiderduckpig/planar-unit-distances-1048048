module

public import UnitDistance.BinaryTower.StripStableLocal

/-! Transfer of the canonical valuation and the residue cardinalities
to the complete discrete valuation field API. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 520000

noncomputable section
open NumberField IsDedekindDomain
open scoped Classical NumberField
namespace UnitDistance.BinaryTower.DirectRelations
open Direct (A B)


open WithZero ClassFieldTower.Martinet.Shafarevich LocalFieldTheory
open scoped ValuativeRel

namespace Under
open Ideal.IsDedekindDomain
variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]

local instance rel : ValuativeRel (v.adicCompletion K) :=
  finitePlaceAdicCompletionValuativeRel K v

local instance nonarch : IsNonarchimedeanLocalField (v.adicCompletion K) :=
  finitePlaceAdicCompletionIsNonarchimedeanLocalField K v

theorem le_one (x : v.adicCompletion K) :
    ValuativeRel.valuation (v.adicCompletion K) x ≤ 1 ↔
      (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) x ≤ 1 := by
  rw [← Valuation.vle_one_iff]
  change (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) x ≤ (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) (1 : v.adicCompletion K) ↔ _
  rw [map_one]

theorem incl_integral (x : v.adicCompletion K) :
    (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) x ≤ 1 ↔
      (Valued.v : Valuation (w.adicCompletion L) ℤᵐ⁰) (incl v w x) ≤ 1 := by
  have h₁ : IsClopen {x : v.adicCompletion K |
      (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) x ≤ 1} :=
    Valued.isClopen_integer (Γ₀:=ℤᵐ⁰) _
  have h₂ : IsClopen {x : v.adicCompletion K |
      (Valued.v : Valuation (w.adicCompletion L) ℤᵐ⁰) (incl v w x) ≤ 1} :=
    (Valued.isClopen_integer (Γ₀:=ℤᵐ⁰) _).preimage (incl_continuous v w)
  refine (v.denseRange_algebraMap K).induction_on x
    ((Homeomorph.refl _).isClosed_setOfPred_iff h₁ h₂) ?_
  intro y
  have hK : (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)
      (algebraMap K _ y) = v.valuation K y := v.valuedAdicCompletion_eq_valuation' y
  have hL : (Valued.v : Valuation (w.adicCompletion L) ℤᵐ⁰)
      (algebraMap L _ (algebraMap K L y)) = w.valuation L (algebraMap K L y) :=
    w.valuedAdicCompletion_eq_valuation' _
  rw [incl_base,hK,hL,
    ← HeightOneSpectrum.valuation_liesOver L v]
  exact (pow_le_one_iff_of_nonneg zero_le (ramificationIdx'_ne_zero_of_liesOver
    w.asIdeal v.ne_bot)).symm

theorem incl_ext :
    letI := (incl v w).toAlgebra
    Valuation.HasExtension (ValuativeRel.valuation (v.adicCompletion K))
      (ValuativeRel.valuation (w.adicCompletion L)) := by
  let _ := (incl v w).toAlgebra
  refine ⟨?_⟩
  rw [Valuation.isEquiv_iff_val_le_one]
  intro x
  exact (le_one v x).trans ((incl_integral v w x).trans (le_one w _).symm)

def integers :
    (localCompleteDVF (v.adicCompletion K)).valuationSubring ≃+* Valued.integer (v.adicCompletion K) where
  toFun x := ⟨x.1,(le_one v _).mp x.2⟩
  invFun x := ⟨x.1,(le_one v _).mpr x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem residue_card :
    Nat.card (localCompleteDVF (v.adicCompletion K)).residueField =
      Nat.card (Valued.ResidueField (v.adicCompletion K)) :=
  Nat.card_congr (IsLocalRing.ResidueField.mapEquiv (integers v)).toEquiv

end Under

variable (j : Fin 2)

scoped instance adicCharZero : CharZero (Adic j) :=
  ProfileDirect.MarkStage.local_char _

scoped instance adicRel : ValuativeRel (Adic j) :=
  finitePlaceAdicCompletionValuativeRel B (dyads j)

scoped instance adicNonarch : IsNonarchimedeanLocalField (Adic j) :=
  finitePlaceAdicCompletionIsNonarchimedeanLocalField B (dyads j)

scoped instance smallRel : ValuativeRel (SmallAdic j) :=
  finitePlaceAdicCompletionValuativeRel A (lowerDyad j)

scoped instance smallNonarch : IsNonarchimedeanLocalField (SmallAdic j) :=
  finitePlaceAdicCompletionIsNonarchimedeanLocalField A (lowerDyad j)

scoped instance adicExt : Valuation.HasExtension (ValuativeRel.valuation (SmallAdic j))
    (ValuativeRel.valuation (Adic j)) :=
  Under.incl_ext (lowerDyad j) (dyads j)

abbrev adic_int : (localCompleteDVF (Adic j)).valuationSubring ≃+* Valued.integer (Adic j) :=
  Under.integers (dyads j)

theorem adic_card : Nat.card (localCompleteDVF (Adic j)).residueField = 2 ^ (8+2*j.val) := by
  rw [Under.residue_card,reduce_card]
  fin_cases j
  · exact Direct.norm_D4
  · exact Direct.norm_D5

theorem small_card : Nat.card (localCompleteDVF (SmallAdic j)).residueField = 2 ^ (4+j.val) :=
  (Under.residue_card (lowerDyad j)).trans (lower_card j)

end UnitDistance.BinaryTower.DirectRelations
