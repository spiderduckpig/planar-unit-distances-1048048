module

public import UnitDistance.BinaryTower.MarkStageNine
public import UnitDistance.BinaryTower.MarkStageFox
public import UnitDistance.BinaryTower.MarkStageDyadic
public import UnitDistance.BinaryTower.DirectReduction

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

/-! Local bounds and a presentation aligned with the dyadic pivots. -/

noncomputable section
open NumberField IsDedekindDomain UnitDistance.NumberFieldAnalysis
open scoped Classical NumberField
namespace UnitDistance.BinaryTower.ProfileDirect.MarkStage
open Direct (B)
open DirectRelations (Support d)
open DirectRelations.Eleven (Γ Omega χ)

open DirectRelations.Eleven (Presentation LocalGal res)
open UnitDistance.MixedTower.Groups (Source sourceGen)
open ProCGroups.Presentations
open CoinFive.Cover
open GroupAugmentation
local notation "k" => ZMod 2

open DirectRelations (Adic)
open DirectRelations.Eleven (dyadic_pivot)
open UnitDistance.Octic UnitDistance.MixedTower.Relations
open LocalFieldTheory RamificationTheory.LocalField Filter
open scoped ValuativeRel

attribute [local instance] finite galois number

theorem cap_lt_two (j : Fin 2) : cap j < 2 := by
  rw [cap_values]
  fin_cases j <;> norm_num

variable {D : Fin 2 → Type} [∀ j, Group (D j)]
    (δ : ∀ j : Fin 2, LocalGal j →* D j)

def BoundedAt (j : Fin 2) : Prop :=
  ∃ (E : IntermediateField (Adic j) (AlgebraicClosure (Adic j)))
    (_ : FiniteDimensional (Adic j) E) (_ : IsGalois (Adic j) E),
    E.fixingSubgroup ≤ (δ j).ker ∧
      ∀ r > cap j, localUpperRamificationGroup (Adic j) E r = ⊥

theorem cut_factors (j : Fin 2) (h : BoundedAt δ j) :
    Factors (quotient (localRelations δ)).toMonoidHom j := by
  obtain ⟨E,hf,hg,hk,hu⟩ := h
  refine ⟨E,hf,hg,?_,hu⟩
  intro g hg
  exact project_local (localRelations δ) markedFrob j
    (show res j g ∈ localRelations δ j from ⟨g,hk hg,rfl⟩)

theorem aligned_presentation (hd : ∀ j, BoundedAt δ j) :
    ∃ (P : Presentation) (σ : ∀ j, LocalGal j)
      (x : ∀ j, Fin (f j + 1) → LocalGal j),
      Aligned (localRelations δ) P ∧
      ∀ j, δ j (σ j) = 1 ∧ P.π (sourceGen (Fin.natAdd 9 j)) = res j (σ j) ∧
        Generates (Fin.cons (σ j) (x j) : Fin (f j + 2) → LocalGal j) := by
  have step (j : Fin 2) :
      ∃ (g : LocalGal j) (u : Fin (f j + 1) → LocalGal j), δ j g = 1 ∧
        χ (res j g) = Elementary.gen 11 (Fin.natAdd 9 j) ∧
        Generates (Fin.cons g u : Fin (f j + 2) → LocalGal j) := by
    obtain ⟨E,hf,hg,hk,hu⟩ := hd j
    exact pivot_letters j (δ j) E hk (hu 2 (cap_lt_two j))
  choose σ x h using step
  obtain ⟨P,hP⟩ := pivot_presentation σ (fun j => (h j).2.1)
  exact ⟨P,σ,x,fun j => ⟨σ j,(h j).1,(hP j).symm⟩,
    fun j => ⟨(h j).1,hP j,(h j).2.2⟩⟩

end UnitDistance.BinaryTower.ProfileDirect.MarkStage
