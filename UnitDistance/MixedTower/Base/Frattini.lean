module

public import UnitDistance.MixedTower.Base.Character
public import UnitDistance.MixedTower.Base.Roots
public import UnitDistance.Sqrt241.Generators.Kummer
public import UnitDistance.Sqrt241.ProP.MaximalProPGroup
public import UnitDistance.ProTwoElementaryQuotient

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-!
# The Frattini field over the octic base

Following the quadratic-extension argument in `Sqrt241.Generators.Kummer`
and `Sqrt241.Generators.Frattini`, we identify the exact kernel by passing
from each index-two subgroup to its quadratic fixed field.
-/

noncomputable section
open NumberField ClassFieldTower.Sawin ClassFieldTower.ProP
open ProCGroups.Generation ProCGroups.FiniteGeneration
open UnitDistance.Sqrt241.ProP
namespace UnitDistance.MixedTower.Base

theorem V_sq (a : V) : a ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  change (2 : ℕ) • a.toAdd = 0
  funext i
  simp [show (2 : ZMod 2) = 0 by decide]

theorem card_V : Nat.card V = 2 ^ 11 := by
  rw [Nat.card_congr (Multiplicative.toAdd : V ≃ _)]
  simp

namespace Data

variable {B : Type} [Field B] [NumberField B] (D : Data B)

theorem mem_lift_elementary (x : AlgebraicClosure B) (a : B)
    (ha : IsSquare (algebraMap B D.elementary a)) (hx : x^2 = algebraMap B _ a) :
    x ∈ IntermediateField.lift D.elementary := by
  obtain ⟨b,hb⟩ := ha
  let f := (Omega B).val.comp D.elementary.val
  have hm : f b ∈ IntermediateField.lift D.elementary :=
    (IntermediateField.mem_lift (b : Omega B)).mpr b.property
  have hs : x^2 = (f b)^2 := by rw [hx,← map_pow,sq,← hb,AlgHom.commutes]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
  · exact h.symm ▸ hm
  · exact h.symm ▸ neg_mem hm

theorem quadratic_le (L : IntermediateField B (AlgebraicClosure B))
    [FiniteDimensional B L] [NumberField L]
    (h2 : Module.finrank B L = 2) (hL : IsUnramifiedAtFinitePlacesOutside B L (S B)) :
    L ≤ IntermediateField.lift D.elementary := by
  have hfree : Module.Free B L := Module.Free.of_divisionRing B L
  have : Algebra.IsQuadraticExtension B L := { toFree := hfree, finrank_eq_two' := h2 }
  intro x hx
  let y : L := ⟨x,hx⟩
  set t : B := Algebra.trace B L y
  set n : B := Algebra.norm B y
  set β : L := 2 * y - algebraMap B L t with hβdef
  set a : B := t ^ 2 - 4 * n with hadef
  have hsq := Algebra.IsQuadraticExtension.sq_eq_trace_smul_sub_norm B y
  have hβ : β ^ 2 = algebraMap B L a := by
    rw [hβdef,hadef,map_sub,map_mul,map_pow,map_ofNat]
    rw [Algebra.smul_def] at hsq
    linear_combination 4 * hsq
  have hxβ : x = (1 / 2 : AlgebraicClosure B) * ((β : AlgebraicClosure B) +
      algebraMap B _ t) := by
    have hc : (β : AlgebraicClosure B) = 2 * x - algebraMap B _ t := by
      change L.val β = _
      rw [hβdef,map_sub,map_mul,map_ofNat,AlgHom.commutes]
      rfl
    rw [hc]
    ring
  have ha := D.elementary_isSquare_of_valuation a
    (Sqrt241.Tower.isSquare_valuation_of_unramifiedOutside hL a β hβ)
  have hβmem := D.mem_lift_elementary (L.val β) a ha
    (by rw [← map_pow,hβ,AlgHom.commutes])
  rw [hxβ]
  apply mul_mem
  · apply div_mem (one_mem _) (ofNat_mem _ 2)
  · exact add_mem hβmem (IntermediateField.algebraMap_mem _ t)

local instance finiteGaloisLayerNumberField
    (E : FiniteGaloisIntermediateField B (AlgebraicClosure B)) : NumberField E :=
  NumberField.of_module_finite B E

theorem indexTwo_le (U : OpenNormalSubgroup (Γ B)) (hU : (U : Subgroup (Γ B)).index = 2) :
    IntermediateField.fixedField (U : Subgroup (Γ B)) ≤ D.elementary := by
  let st := proPOpenNormalStage B 2 (S B) U
  have hfield : st.val.toIntermediateField =
      IntermediateField.lift (IntermediateField.fixedField (U : Subgroup (Γ B))) :=
    proPOpenNormalStage_field B 2 (S B) U
  have : IsGalois B st.val.toIntermediateField := st.val.isGalois
  have : (U : Subgroup (Γ B)).Normal := U.isNormal'
  have hdeg : Module.finrank B st.val.toIntermediateField = 2 := by
    rw [← IsGalois.card_aut_eq_finrank,
      ← Nat.card_congr (proPOpenNormalQuotientEquivStage B 2 (S B) U).toEquiv,
      ← Subgroup.index_eq_card]
    exact hU
  have hle := D.quadratic_le st.val.toIntermediateField hdeg st.property.2
  rw [hfield] at hle
  exact fun x hx => (IntermediateField.mem_lift x).mp (hle ((IntermediateField.mem_lift x).mpr hx))

theorem χ_ker_le (U : OpenNormalSubgroup (Γ B)) (hU : (U : Subgroup (Γ B)).index = 2) :
    D.χ.toMonoidHom.ker ≤ (U : Subgroup (Γ B)) := by
  have h := IntermediateField.fixingSubgroup_antitone (D.indexTwo_le U hU)
  have hc := InfiniteGalois.fixingSubgroup_fixedField
    (⟨(U : Subgroup (Γ B)), U.isClosed⟩ : ClosedSubgroup (Γ B))
  rw [hc,← D.χ_fixing] at h
  exact h

theorem χ_ker : D.χ.toMonoidHom.ker = closedPowerCommutator 2 (Γ B) :=
  (ProTwoElementaryQuotient.closedPowerCommutator_eq_ker
    (maximalProPOutside_galoisGroup_hasPGroupOpenNormalBasis B 2 (S B)) D.χ V_sq D.χ_ker_le).symm

include D in
theorem generatorRank :
    TopologicallyGeneratedByAtMost 11 (Γ B) ∧ topologicalGeneratorRank (Γ B) = 11 :=
  ProTwoElementaryQuotient.generatorRank_of_quadratic_quotient
    (maximalProPOutside_galoisGroup_hasPGroupOpenNormalBasis B 2 (S B))
    D.χ D.χ_surjective V_sq D.χ_ker_le 11 card_V

end Data
end UnitDistance.MixedTower.Base
