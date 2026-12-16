module

public import UnitDistance.ProTwoCompletedSubstitution
import Mathlib.GroupTheory.PGroup

@[expose] public section
set_option maxHeartbeats 1300000

/-!
# Simultaneous lifts in an infinite and a finite quotient

Letters in the absolute group are assumed to generate in all finite
two-group quotients. They can therefore match a prescribed element
in both a global pro-two group and a chosen local quotient by one
profinite word.
-/

noncomputable section
namespace UnitDistance.MixedTower.Relations
open ProCGroups ProCGroups.ProC GroupAugmentation

variable {A I : Type} [Group A] [TopologicalSpace A]

def Generates (x : I → A) : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
    (ρ : A →ₜ* G), IsPGroup 2 G → Function.Surjective ρ →
      Subgroup.closure (Set.range (fun i => ρ (x i))) = ⊤

theorem Generates.words {x : I → A} (h : Generates x)
    {P : Type} [Group P] [Finite P] [TopologicalSpace P] [DiscreteTopology P]
    (ρ : A →ₜ* P) (hp : IsPGroup 2 P) (a : A) :
    ∃ w : FreeGroup I, ρ (FreeGroup.lift x w) = ρ a := by
  let r := ProCGroups.ContinuousMonoidHom.rangeRestrict ρ
  have hs : Function.Surjective r := by
    intro b
    obtain ⟨g,hg⟩ := b.2
    exact ⟨g, Subtype.ext hg⟩
  have hh := h _ r (hp.to_subgroup _) hs
  have hr : Subgroup.closure (Set.range (fun i => r (x i))) ≤
      (r.toMonoidHom.comp (FreeGroup.lift x)).range := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨FreeGroup.of i, by simp⟩
  rw [hh] at hr
  obtain ⟨w, hw⟩ := hr (show r a ∈ (⊤ : Subgroup _) from trivial)
  exact ⟨w,congrArg Subtype.val hw⟩

theorem prod_two {G D : Type} [Group G] [Group D] [Finite G] [Finite D]
    (h : IsPGroup 2 G) (k : IsPGroup 2 D) : IsPGroup 2 (G × D) := by
  obtain ⟨n,hn⟩ := h.exists_card_eq
  obtain ⟨m,hm⟩ := k.exists_card_eq
  exact IsPGroup.of_card (n := n+m) (by rw [Nat.card_prod,hn,hm,pow_add])

variable [IsTopologicalGroup A] [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
  {G D : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [Group D] [Finite D] [TopologicalSpace D] [DiscreteTopology D]

theorem Generates.simultaneous {x : I → A} (h : Generates x)
    (ρ : A →ₜ* G) (δ : A →ₜ* D) (hg : HasPGroupOpenNormalBasis 2 G) (hd : IsPGroup 2 D)
    (a : A) :
    ∃ w : CompletedWords I, ρ (completionMap x w) = ρ a ∧ δ (completionMap x w) = δ a := by
  let f := completionMap x
  let Y := {w | δ (f w) = δ a}
  let T := (ρ ∘ f) '' Y
  have hc : IsClosed T :=
    ((isClosed_eq (δ.continuous.comp f.continuous) continuous_const).isCompact.image
      (ρ.continuous.comp f.continuous)).isClosed
  suffices ρ a ∈ T by
    obtain ⟨w, hw, he⟩ := this
    exact ⟨w, he, hw⟩
  by_contra hn
  let W := (fun g => ρ a * g) ⁻¹' Tᶜ
  have hopen : IsOpen W := hc.isOpen_compl.preimage (continuous_const.mul continuous_id)
  have hone : (1 : G) ∈ W := by simpa [W] using hn
  obtain ⟨U,hU⟩ := HasOpenNormalBasisInClass.exists_openNormalSubgroupInClass_sub_open_nhds_of_one
    hg hopen hone
  let q := OpenNormalSubgroupInClass.quotientProj U
  let : Finite (G ⧸ (U.1 : Subgroup G)) := U.2.1
  have hp : IsPGroup 2 (G ⧸ (U.1 : Subgroup G)) := U.2.2
  obtain ⟨w,hw⟩ := h.words ((q.comp ρ).prod δ) (prod_two hp hd) a
  have h1 : q (ρ a) = q (ρ (FreeGroup.lift x w)) := congrArg Prod.fst hw.symm
  have h2 : δ (FreeGroup.lift x w) = δ a := congrArg Prod.snd hw
  have hin : (ρ a)⁻¹ * ρ (FreeGroup.lift x w) ∈ (U.1 : Subgroup G) :=
    QuotientGroup.eq.mp h1
  have ho : ρ a * ((ρ a)⁻¹ * ρ (FreeGroup.lift x w)) ∉ T := hU hin
  rw [mul_inv_cancel_left] at ho
  exact ho ⟨wordCompletion I w, by simp [Y,f,h2], by simp [f]⟩

end UnitDistance.MixedTower.Relations
