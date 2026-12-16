module

public import UnitDistance.BinaryTower.MarkStagePivot
public import UnitDistance.BinaryTower.MarkStageClasses
public import UnitDistance.BinaryTower.MarkStageFirst

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

/-! Generator bounds at the two dyads. The generating letters range over
every finite two-group image simultaneously. Under an upper cutoff below
two one letter may be placed in the kernel, leaving nine or eleven. -/

noncomputable section
open NumberField IsDedekindDomain
open scoped Classical NumberField
namespace UnitDistance.BinaryTower.ProfileDirect.MarkStage
open Direct (B)
open DirectRelations (Support d)
open DirectRelations.Eleven (Γ Omega χ)

open DirectRelations (Adic)
open DirectRelations.Eleven (LocalGal localRoot localRoot_sq res res_zero dyadic_pivot)
open UnitDistance.Octic UnitDistance.MixedTower.Relations
open LocalFieldTheory RamificationTheory.LocalField
open scoped ValuativeRel

def f (j : Fin 2) : ℕ := (![8,10] : Fin 2 → ℕ) j

variable (j : Fin 2)

theorem twelve : ∃ x : Fin 12 → LocalGal j, Generates x := by
  let : CharZero (Adic j) := DirectRelations.Eleven.Presentation.field_zero B (Adic j)
  let : Finite (Letters.classes (Adic j)) := dyadic_square_classes_finite j
  exact Letters.enough 12 ((dyadic_square_classes_card j).trans
    (by fin_cases j <;> decide))

theorem at_dyad : ∃ x : Fin (f j + 2) → LocalGal j, Generates x := by
  let : CharZero (Adic j) := DirectRelations.Eleven.Presentation.field_zero B (Adic j)
  let : Finite (Letters.classes (Adic j)) := dyadic_square_classes_finite j
  exact Letters.enough _ (dyadic_square_classes_card j)

variable {D : Type} [Group D]

theorem pivot_letters (δ : LocalGal j →* D)
    (E : IntermediateField (Adic j) (AlgebraicClosure (Adic j)))
    [FiniteDimensional (Adic j) E] [IsGalois (Adic j) E]
    (hk : E.fixingSubgroup ≤ δ.ker)
    (hu : localUpperRamificationGroup (Adic j) E 2 = ⊥) :
    ∃ (σ : LocalGal j) (x : Fin (f j + 1) → LocalGal j), δ σ = 1 ∧
      χ (res j σ) = Elementary.gen 11 (Fin.natAdd 9 j) ∧
      Generates (Fin.cons σ x : Fin (f j + 2) → LocalGal j) := by
  let : CharZero (Adic j) := DirectRelations.Eleven.Presentation.field_zero B (Adic j)
  let : Finite (Letters.classes (Adic j)) := dyadic_square_classes_finite j
  obtain ⟨σ,hδ,hχ⟩ := dyadic_pivot j δ E hk hu
  let k := Fin.natAdd 9 j
  have hmove : σ (localRoot j k) ≠ localRoot j k := by
    intro h
    have hh := (res_zero j k σ).mpr h
    rw [hχ] at hh
    change (Pi.single k 1 : Fin 11 → ZMod 2) k = 0 at hh
    rw [Pi.single_eq_same] at hh
    exact one_ne_zero hh
  obtain ⟨x,hx⟩ := Letters.first (f j + 1) (dyadic_square_classes_card j) σ _ _
    (localRoot_sq j k) hmove
  exact ⟨σ,x,hδ,hχ,hx⟩

theorem finite_generators [Finite D] [TopologicalSpace D] [DiscreteTopology D]
    (δ : LocalGal j →ₜ* D) (hd : IsPGroup 2 D) (hs : Function.Surjective δ)
    (E : IntermediateField (Adic j) (AlgebraicClosure (Adic j)))
    [FiniteDimensional (Adic j) E] [IsGalois (Adic j) E]
    (hk : E.fixingSubgroup ≤ δ.toMonoidHom.ker) {t : ℝ} (ht : t < 2)
    (hu : ∀ r > t, localUpperRamificationGroup (Adic j) E r = ⊥) :
    ∃ y : Fin (f j + 1) → D, Subgroup.closure (Set.range y) = ⊤ := by
  obtain ⟨σ,x,hδ,_,hx⟩ := pivot_letters j δ.toMonoidHom E hk (hu 2 ht)
  exact ⟨fun i => δ (x i),Letters.drop δ hd hs σ x hδ hx⟩

end UnitDistance.BinaryTower.ProfileDirect.MarkStage
