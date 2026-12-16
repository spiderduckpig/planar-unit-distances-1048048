module

public import UnitDistance.BinaryTower.MarkStagePivotLift
public import UnitDistance.BinaryTower.DirectRestriction

@[expose] public section

/-! At either dyad the quotient kills an element which changes exactly the
sign of the radical defining that prime. This gives both omitted coordinates
in the elementary image of the global kernel. -/

noncomputable section
namespace UnitDistance.BinaryTower.DirectRelations.Eleven

open Direct (B)
open UnitDistance.Octic
open UnitDistance.MixedTower.Base (compVal compVal_apply compVal_equiv)
open UnitDistance.MixedTower.Base.Labels (uniformizer_of_exp)
open UnitDistance.BinaryTower.Ramification.Compare (pivot_lift)
open LocalFieldTheory RamificationTheory.LocalField WithZero
open scoped ValuativeRel Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

variable (j : Fin 2)
local notation "K" => Adic j
local notation "Ω" => AlgebraicClosure (Adic j)
set_option quotPrecheck false
local notation "A" => (localCompleteDVF (Adic j)).valuationSubring
set_option quotPrecheck true

theorem pivot_two : Irreducible (2:A) := by
  apply (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
  apply (localCompleteDVF K).maximalIdeal_eq_span_uniformizer
  apply uniformizer_of_exp (compVal (dyads j))
  exact two_local j

theorem pivot_param :
    ∃ t : A, Irreducible t ∧ localRoot j (Fin.natAdd 9 j) ^ 2 = algebraMap K Ω (t:K) := by
  have hv : (localCompleteDVF K).valuation.IsUniformizer
      (algebraMap B K (param j : B)) := by
    apply uniformizer_of_exp (compVal (dyads j))
    rw [compVal_apply,param_value]
  let t : A := ⟨_,hv.val_lt_one.le⟩
  refine ⟨t,(IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
    ((localCompleteDVF K).maximalIdeal_eq_span_uniformizer hv),?_⟩
  rw [localRoot_sq,d,radical,Fin.append_right]

theorem pivot_other (k : Fin 11) (hk : k ≠ Fin.natAdd 9 j) :
    ∃ u : A, IsUnit u ∧ localRoot j k ^ 2 = algebraMap K Ω (u:K) := by
  have hval : (dyads j).valuation B (d k) = 1 := by
    revert k
    refine Fin.addCases (m:=9) (n:=2) ?_ ?_
    · intro i _
      rw [d,radical,Fin.append_left]
      exact unit_value (dyads j) (units i)
    intro l hl
    rw [d,radical,Fin.append_right]
    exact param_other (fun e => hl (congrArg (Fin.natAdd 9) e))
  have hv : (localCompleteDVF K).valuation (algebraMap B K (d k)) = 1 :=
    (compVal_equiv (dyads j)).eq_one_iff_eq_one.mpr ((compVal_apply _ _).trans hval)
  let u : A := ⟨_,hv.le⟩
  exact ⟨u,(Valuation.valuationSubring.integers
    (v := (localCompleteDVF K).valuation)).isUnit_of_one' hv,localRoot_sq j k⟩

theorem dyadic_pivot {G : Type} [Group G] (δ : LocalGal j →* G)
    (E : IntermediateField K Ω) [FiniteDimensional K E] [IsGalois K E]
    (hk : E.fixingSubgroup ≤ δ.ker) (hu : localUpperRamificationGroup K E 2 = ⊥) :
    ∃ σ : LocalGal j, δ σ = 1 ∧ χ (res j σ) = Elementary.gen 11 (Fin.natAdd 9 j) := by
  let : CharZero K := Presentation.field_zero B K
  obtain ⟨t,ht,hi⟩ := pivot_param j
  obtain ⟨σ,hσ,hm,hf⟩ := pivot_lift K E hu (pivot_two j) (localRoot j)
    (Fin.natAdd 9 j) ht hi (pivot_other j)
  refine ⟨σ,hk hσ,?_⟩
  apply Multiplicative.toAdd.injective
  funext k
  change (χ (res j σ)).toAdd k = (Pi.single (Fin.natAdd 9 j) 1 : Fin 11 → ZMod 2) k
  by_cases he : k = Fin.natAdd 9 j
  · subst k
    rw [Pi.single_eq_same]
    exact (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ (mt (res_zero j _ σ).mp hm)
  rw [Pi.single_eq_of_ne he]
  exact (res_zero j k σ).mpr (hf k he)

end UnitDistance.BinaryTower.DirectRelations.Eleven
