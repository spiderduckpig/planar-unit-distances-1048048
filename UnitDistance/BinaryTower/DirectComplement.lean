module

public import UnitDistance.BinaryTower.DirectPrimitiveRank

@[expose] public section

/-! Prescribe the first seven tangent vectors and the next twenty-one
brackets, followed by thirteen triple brackets. Complete their images independently in every homogeneous layer.
The number of extra lifts is independent of the prescribed vectors. -/
namespace UnitDistance.BinaryTower.DirectGrowth
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open GroupAugmentation
open TenGrowth (k)
noncomputable section
namespace BasisChange

variable {K G : Type} [Field K] [Group G] [Fintype G]
    {m n : ℕ} {x y : A K G}
open Finset Module

variable {y : ℕ → A K G}

def block (n : ℕ) := (range 55).filter fun i => directPlan.degree i=n

def project (y : ℕ → A K G) (n : ℕ) (i : ↥(block n)) :=
  (power K G (n+1)).mkQ (y i)

structure Initial (y : ℕ → A K G) : Prop where
  mem : ∀ i < 55, y i ∈ primitive K G (directPlan.degree i)
  lin : ∀ n, LinearIndependent K (project y n)

def extra (K G : Type) [Field K] [Group G] [Fintype G] (n : ℕ) :=
  finrank K (grade K G n) - (block n).card

theorem complement {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (U V' : Submodule K V) (h : V' ≤ U) :
    ∃ d : ℕ, ∃ b : Fin d → V, d + finrank K V' = finrank K U ∧
      Submodule.span K (Set.range b) ≤ U ∧ U ≤ Submodule.span K (Set.range b) ⊔ V' := by
  obtain ⟨W,hW⟩ := Submodule.exists_isCompl V'
  let X := U ⊓ W
  have hs : X ⊔ V' = U := by
    refine le_antisymm (sup_le inf_le_left h) ?_
    intro x hx
    have ht : x ∈ V' ⊔ W := by rw [hW.sup_eq_top]; trivial
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp ht
    have hz' := U.sub_mem hx (h hy)
    rw [add_sub_cancel_left] at hz'
    exact Submodule.mem_sup.mpr ⟨z,⟨hz',hz⟩,y,hy,add_comm _ _⟩
  have hd : Disjoint X V' := hW.disjoint.symm.mono_left inf_le_right
  let b := Module.finBasis K X
  refine ⟨_,X.subtype ∘ b,?_,?_⟩
  · have he := Submodule.finrank_sup_add_finrank_inf_eq X V'
    rw [hs,hd.eq_bot,finrank_bot,add_zero] at he
    exact he.symm
  · rw [Set.range_comp,Submodule.span_image,b.span_eq,Submodule.map_subtype_top,hs]
    exact ⟨inf_le_left,le_rfl⟩


namespace Initial

variable (h : Initial y)
include h

omit [Fintype G] in
theorem inside (n : ℕ) :
    Submodule.span K (Set.range (project y n)) ≤ grade K G n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  obtain ⟨hi,he⟩ := mem_filter.mp i.property
  have hh := h.mem _ (mem_range.mp hi)
  rw [he] at hh
  exact ⟨_,hh,rfl⟩

theorem dimensions (n : ℕ) :
    extra K G n + (block n).card = finrank K (grade K G n) := by
  have hm := Submodule.finrank_mono (h.inside n)
  rw [finrank_span_eq_card (h.lin n),Fintype.card_coe] at hm
  exact Nat.sub_add_cancel hm

theorem supplement (n : ℕ) :
    ∃ a : Fin (extra K G n) → A K G, (∀ i, a i ∈ primitive K G n) ∧
      grade K G n ≤ Submodule.span K (Set.range ((power K G (n+1)).mkQ ∘ a)) ⊔
        Submodule.span K (Set.range (project y n)) := by
  obtain ⟨d,b,hd,hb,hs⟩ := complement _ _ (h.inside n)
  rw [finrank_span_eq_card (h.lin n),Fintype.card_coe] at hd
  have he : d = extra K G n := Nat.add_right_cancel (hd.trans (h.dimensions n).symm)
  subst d
  have hm (i : Fin (extra K G n)) : ∃ z ∈ primitive K G n, (power K G (n+1)).mkQ z = b i :=
    hb (Submodule.subset_span ⟨i,rfl⟩)
  choose a ha he using hm
  exact ⟨a,ha,by rw [show (power K G (n+1)).mkQ ∘ a = b from funext he];exact hs⟩

end Initial
end BasisChange
end

end UnitDistance.BinaryTower.DirectGrowth
