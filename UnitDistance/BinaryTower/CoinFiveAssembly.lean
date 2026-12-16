module

public import UnitDistance.BinaryTower.CoinFiveLocalStage

@[expose] public section

/-! Assemble both dyadic choices at the same finite global stage.
The aligned presentation and the common size bound are chosen
after the two kernels have been fixed. -/
namespace UnitDistance.BinaryTower.ProfileDirect.MarkStage
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
set_option backward.privateInPublic true
noncomputable section

open Direct (B)
open DirectRelations (SmallAdic Adic LocalClosure)
open DirectRelations.Eleven (LocalGal res Γ χ Presentation)
open UnitDistance.MixedTower.Groups (sourceGen)
open UnitDistance.MixedTower.Relations (Generates)
open CoinFive.Cover (level)
open SixGrowth (Character)
open scoped UnitDistance.BinaryTower.DirectRelations

attribute [local instance] finite galois number

theorem arithmetic_of_stages (k : ℕ)
    {D : Fin 2 → Type} [∀ j, Group (D j)] [∀ j, TopologicalSpace (D j)]
    (δ : ∀ j : Fin 2, LocalGal j →ₜ* D j) (R : Fin 2 → ℕ)
    (h : ∀ j, LocalStage k j (f j - 1) (D j) (δ j) (R j)) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra B K) (_ : IsGalois B K),
      Arithmetic K k := by
  let ρ := fun j => (δ j).toMonoidHom
  let ℓ := localRelations ρ
  have hd : ∀ j, BoundedAt ρ j := fun j => (h j).through
  have hl : Unchanged ℓ := by
    intro j y hy
    obtain ⟨x,hx,rfl⟩ := hy
    exact (h j).signs x hx
  have hs : ∀ x, quotient ℓ x = 1 → quotient ℓ (conjugation.action x) = 1 :=
    conjugation.project_stable ℓ off fun j =>
      conjugation.res_stable j (δ j).toMonoidHom.ker (h j).stable
  obtain ⟨P,σ,x,ha,hx⟩ := aligned_presentation ρ hd
  have hr : ∃ M, Nonempty (DirectGrowth.Rows (StageGal ℓ P k) k M) := by
    refine stage_rows ℓ P hl ha (Nat.le_succ k) ?_
    intro q hq c hk hc
    let M := max (Nat.card (StageGal ℓ P k)) (max k (max (R 0) (R 1)))
    have hG : Nat.card (StageGal ℓ P k) ≤ M := le_max_left _ _
    refine ⟨M,hG,(le_max_left _ _).trans (le_max_right _ _),?_⟩
    intro j
    have hR : R j ≤ M := by
      unfold M
      apply le_trans _ (le_max_right _ _)
      apply le_trans _ (le_max_right _ _)
      fin_cases j
      · exact le_max_left _ _
      · exact le_max_right _ _
    have s := (h j).rows ℓ rfl P (StageGal ℓ P k) q hq c hk hc M hR hG
      (σ j) (hx j).1 (hx j).2.1
    fin_cases j
    · exact s (x 0) (hx 0).2.2
    · exact s (x 1) (hx 1).2.2
  obtain ⟨M,hm⟩ := hr
  exact ⟨field (stageU ℓ P k),inferInstance,number _,inferInstance,galois _,
    arithmetic_of_rows ℓ P k conjugation hl ha hs (fun j => cut_factors ρ j (hd j)) hm.some⟩

theorem arithmetic_of_local (k : ℕ) (h₀ : HasLocalStage k 0 7) (h₁ : HasLocalStage k 1 9) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra B K) (_ : IsGalois B K),
      Arithmetic K k := by
  have h : ∀ j, HasLocalStage k j (f j - 1) := by
    intro j
    fin_cases j
    · exact h₀
    · exact h₁
  unfold HasLocalStage at h
  choose D grp top δ R hδ using h
  exact arithmetic_of_stages k δ R hδ

end
end UnitDistance.BinaryTower.ProfileDirect.MarkStage
