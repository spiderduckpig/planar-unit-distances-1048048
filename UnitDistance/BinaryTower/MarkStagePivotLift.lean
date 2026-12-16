module

public import UnitDistance.BinaryTower.MarkStagePivotLocal
public import Mathlib.FieldTheory.Galois.GaloisClosure

@[expose] public section

/-! Lift one upper-level-two automorphism to the algebraic closure.
The finite auxiliary extension contains the given local quotient field
and all the sign tests. -/

noncomputable section
namespace UnitDistance.BinaryTower.Ramification.Compare

open UnitDistance.MixedTower.Local
open LocalFieldTheory RamificationTheory.LocalField
open scoped ValuativeRel Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

variable (K : Type) [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
local notation "Ω" => AlgebraicClosure K
set_option quotPrecheck false
local notation "A" => (localCompleteDVF K).valuationSubring
set_option quotPrecheck true

theorem pivot_lift (E : IntermediateField K Ω) [FiniteDimensional K E] [IsGalois K E]
    (hu : localUpperRamificationGroup K E 2 = ⊥) (h2 : Irreducible (2:A))
    {I : Type} [Finite I] (r : I → Ω) (i : I)
    {t : A} (ht : Irreducible t) (hi : r i ^ 2 = algebraMap K Ω (t:K))
    (hunit : ∀ k, k ≠ i → ∃ u : A, IsUnit u ∧ r k ^ 2 = algebraMap K Ω (u:K)) :
    ∃ σ ∈ E.fixingSubgroup, σ (r i) ≠ r i ∧ ∀ k, k ≠ i → σ (r k) = r k := by
  let N := (FiniteGaloisIntermediateField.adjoin K (Set.range r)).toIntermediateField
  let M := E ⊔ N
  have hEM : E ≤ M := le_sup_left
  have hNM : N ≤ M := le_sup_right
  let : Algebra E M := (IntermediateField.inclusion hEM).toAlgebra
  have : IsScalarTower K E M := IsScalarTower.of_algebraMap_eq (congrFun rfl)
  let y : I → M := fun k => ⟨r k, hNM
    (FiniteGaloisIntermediateField.subset_adjoin K (Set.range r) (Set.mem_range_self k))⟩
  have hy : y i ^ 2 = algebraMap K M (t:K) := Subtype.ext hi
  obtain ⟨τ,hτ,hm⟩ := move_uniformizer K M h2 ht hy
  have hr : res K E M τ = 1 := by
    have hh : res K E M τ ∈ localUpperRamificationGroup K E 2 := by
      rw [← upper_restrict K E M 2]
      exact ⟨τ,hτ,rfl⟩
    rwa [hu,Subgroup.mem_bot] at hh
  obtain ⟨σ,hσ⟩ := AlgEquiv.restrictNormalHom_surjective Ω τ
  have he (x : M) : σ (x:Ω) = (τ x:Ω) := by
    rw [← hσ]
    exact (σ.restrictNormal_commutes M x).symm
  refine ⟨σ,?_,?_,?_⟩
  · rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    let z : E := ⟨x,hx⟩
    have hz : algebraMap E M (res K E M τ z) = τ (algebraMap E M z) :=
      τ.restrictNormal_commutes E z
    rw [hr, AlgEquiv.one_apply] at hz
    exact (he (algebraMap E M z)).trans (congrArg M.val hz.symm)
  · intro h
    exact hm (Subtype.ext ((he (y i)).symm.trans h))
  · intro k hk
    obtain ⟨u,hu',hs⟩ := hunit k hk
    have hy' : y k ^ 2 = algebraMap K M (u:K) := Subtype.ext hs
    exact (he (y k)).trans (congrArg M.val (Transport.fix_square K M h2 hu' hy' hτ))

end UnitDistance.BinaryTower.Ramification.Compare
