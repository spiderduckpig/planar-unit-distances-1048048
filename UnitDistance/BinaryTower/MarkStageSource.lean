module

public import UnitDistance.BinaryTower.MarkStageComplete
public import UnitDistance.BinaryTower.DirectRestriction
public import UnitDistance.BinaryTower.CoinFiveCoverCut

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

/-! Choose the last two generators in the images of the given local kernels.
The first nine letters then generate in every discrete quotient of the cut. -/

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

open UnitDistance.Octic
open DirectRelations.Eleven (χ_surjective lifts_generate generatorRank)
open UnitDistance.MixedTower.Relations (has_basis)

theorem pivot_presentation (σ : ∀ j : Fin 2, LocalGal j)
    (h : ∀ j, χ (res j (σ j)) = Elementary.gen 11 (Fin.natAdd 9 j)) :
    ∃ P : Presentation, ∀ j, P.π (sourceGen (Fin.natAdd 9 j)) = res j (σ j) := by
  choose a ha using fun i : Fin 9 => χ_surjective (Elementary.gen 11 (Fin.castAdd 2 i))
  let x : Fin 11 → Γ := Fin.append a (fun j => res j (σ j))
  have hx : ∀ i, χ (x i) = Elementary.gen 11 i := by
    refine Fin.addCases (m := 9) (n := 2) ?_ ?_
    · intro i
      unfold x
      rw [Fin.append_left,ha]
    · intro i
      unfold x
      rw [Fin.append_right,h]
  obtain ⟨π,hs,hm,hg⟩ := FiniteFreeProTwo.exists_minimal_surjection_for_generators
    (has_basis B Support) 11 x (lifts_generate x hx) generatorRank.2
  refine ⟨⟨π,hs,hm,fun i => by rw [hg,hx]⟩,fun j => ?_⟩
  change π (sourceGen _) = _
  rw [hg]
  exact Fin.append_right _ _ _

def localRelations {D : Fin 2 → Type} [∀ j, Group (D j)]
    (δ : ∀ j : Fin 2, LocalGal j →* D j) (j : Fin 2) : Set Γ :=
  res j '' ((δ j).ker : Set (LocalGal j))

variable (ℓ : Fin 2 → Set Γ) (P : Presentation)

def Aligned : Prop := ∀ j, P.π (sourceGen (Fin.natAdd 9 j)) ∈ ℓ j

abbrev Global := CoinFive.Cover.Cut ℓ markedFrob
abbrev quotient := project ℓ markedFrob
abbrev source := (quotient ℓ).comp P.π

theorem source_onto : Function.Surjective (source ℓ P) :=
  (project_onto ℓ markedFrob).comp P.onto

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (q : Global ℓ →ₜ* G)

def nine (i : Fin 9) : G := letters (source ℓ P) q (Fin.castAdd 2 i)

omit [DiscreteTopology G] in
theorem last_one (h : Aligned ℓ P) (j : Fin 2) :
    letters (source ℓ P) q (Fin.natAdd 9 j) = 1 := by
  change q (project ℓ markedFrob (P.π (sourceGen _))) = 1
  rw [project_local ℓ markedFrob j (h j),map_one]

theorem nine_span (hq : Function.Surjective q) (h : Aligned ℓ P) :
    Subgroup.closure (Set.range (nine ℓ P q)) = ⊤ := by
  apply top_unique
  rw [← span_letters (source ℓ P) (source_onto ℓ P) q hq]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i,rfl⟩
  refine Fin.addCases (m := 9) (n := 2) ?_ ?_ i
  · intro j
    exact Subgroup.subset_closure ⟨j,rfl⟩
  · intro j
    rw [last_one ℓ P q h]
    exact Subgroup.one_mem _

end UnitDistance.BinaryTower.ProfileDirect.MarkStage
