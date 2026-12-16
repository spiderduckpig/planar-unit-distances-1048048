module

public import UnitDistance.BinaryTower.MarkStageSource
public import UnitDistance.BinaryTower.MarkStageSpare

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

/-! The first nine Fox coordinates give the cocycle used by the local
relations. Three explicit rows restore the other coordinates for global coverage. -/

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

variable (ℓ : Fin 2 → Set Γ) (P : Presentation)
    {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]
    (q : Global ℓ →ₜ* G) (hq : Function.Surjective q)

include P hq in
omit [Finite G] in
theorem finite_two : IsPGroup 2 G :=
  isPGroup_of_freeProTwo_surjective _ (FiniteFreeProTwo.isFree 11)
    (q.comp (source ℓ P)) (hq.comp (source_onto ℓ P))

def fox (hq : Function.Surjective q) : P.FoxImage (q.comp (quotient ℓ)).toMonoidHom where
  D x := trim (D (q.comp (source ℓ P)) x)
  lc S := D_lc (q.comp (source ℓ P)) (finite_two ℓ P q hq) (trim ⁻¹' S)
  one := by
    rw [D_one _ (finite_two ℓ P q hq)]
    funext i
    simp [trim]
  product x y := by
    funext i
    rw [D_product _ (finite_two ℓ P q hq)]
    by_cases h : i.val < 9 <;> simp [trim,h,source]

variable {a b : Submodule k (SixGrowth.V G)}

omit [TopologicalSpace G] [DiscreteTopology G] [Finite G] in
theorem restore (v : SixGrowth.V G) (h : trim v ∈ a ⊔ b)
    (m : Fin 2 → SixGrowth.V G) (n : ℕ) :
    v ∈ total (a ⊔ spare G) b m n := by
  apply Submodule.mem_sup_left
  apply Submodule.mem_sup_left
  have h₁ : trim v ∈ (a ⊔ spare G) ⊔ b :=
    (sup_le_sup_right (le_sup_left : a ≤ a ⊔ spare G) b) h
  have h₂ : v - trim v ∈ (a ⊔ spare G) ⊔ b :=
    Submodule.mem_sup_left (Submodule.mem_sup_right (mem_spare v))
  exact (sub_add_cancel v (trim v)) ▸ ((a ⊔ spare G) ⊔ b).add_mem h₂ h₁

def markWords (P : Presentation) (i : Fin 2) : CoinFive.Cover.Source :=
  (P.onto (markedFrob i)).choose

theorem markWords_spec (i : Fin 2) : P.π (markWords P i) = markedFrob i :=
  (P.onto (markedFrob i)).choose_spec

abbrev markRows := CoinFive.Cover.marks (q.comp (source ℓ P)) (markWords P)

theorem cover [IsTopologicalGroup G] {n : ℕ} (hn : q.toMonoidHom.ker ≤ level (Global ℓ) n)
    (ha : Presentation.Stable a) (hb : Presentation.Stable b)
    (hker : ∀ x, P.π x = 1 → (fox ℓ P q hq).D x ∈ a ⊔ b)
    (hl : ∀ j, ∀ g ∈ ℓ j, ∃ x, P.π x = g ∧ (fox ℓ P q hq).D x ∈ a ⊔ b) :
    LinearMap.ker (SixGrowth.boundary (append (letters (source ℓ P) q))) ≤
      total (a ⊔ spare G) b (markRows ℓ P q) n := by
  refine global_cover P.π P.onto (quotient ℓ) (project_onto ℓ markedFrob) q hq hn
    (project_ker ℓ markedFrob) (markWords P) (markWords_spec P)
    _ _ (stable_add a (spare G) ha stable_spare) hb
    (Submodule.mem_sup_right dummy_mem) ?_ ?_
  · exact fun x hx => restore _ (hker x hx) _ _
  intro j g hg
  obtain ⟨x,hx,hr⟩ := hl j g hg
  exact ⟨x,hx,restore _ hr _ _⟩

end UnitDistance.BinaryTower.ProfileDirect.MarkStage
