module

public import UnitDistance.BinaryTower.DirectInventory

@[expose] public section

/-! Complete the prescribed 55 lifts to homogeneous group directions at
all weights. There are no directions at or beyond the group order. -/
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
open ExtendField
variable [Algebra k K]

omit [Algebra k K] in
theorem recover {z : ℕ → A K G} {w : ℕ → ℕ} {S : Finset ℕ}
    (h : grade K G n ≤ (singletons z w S n).map (power K G (n+1)).mkQ) :
    primitive K G n ≤ singletons z w S n ⊔ power K G (n+1) := by
  intro a ha
  obtain ⟨u,hu,he⟩ := h (show (power K G (n+1)).mkQ a ∈ grade K G n from ⟨a,ha,rfl⟩)
  have hm : a-u ∈ power K G (n+1) := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (power K G (n+1)).mkQ _ = 0
    rw [map_sub,he,sub_self]
  exact Submodule.mem_sup.mpr ⟨u,hu,a-u,hm,by abel⟩

theorem Initial.complete (h : Initial y) (hG : IsPGroup 2 G) :
    ∃ z : ℕ → A K G, (∀ i < 55, z i=y i) ∧ Directions z (fees K G) (inventory K G) := by
  choose a ha hs using h.supplement
  let g : Spare K G → A K G := fun p => a (p.1.val+1) p.2
  let z := Function.extend number g y
  have he (i : ℕ) (hi : i < 55) : z i = y i := fixed g y hi
  have he' (p : Spare K G) : z (number p) = g p := number_inj.extend_apply _ _ _
  refine ⟨z,he,from_directions ?_ ?_ fee_pos⟩
  · intro i hi
    rcases mem_union.mp hi with hi|hi
    · have hi' := mem_range.mp hi
      rw [he _ hi',fee_first _ hi']
      exact h.mem _ hi'
    obtain ⟨p,_,rfl⟩ := mem_image.mp hi
    rw [he',fee_spare]
    exact ha _ _
  intro n hn
  by_cases hh : Nat.card G ≤ n
  · have ht := (show primitive K G n ≤ power K G n from below).trans (power_antitone K G hh)
    rw [nilpotent hG] at ht
    exact ht.trans bot_le
  apply recover
  apply (hs n).trans
  apply sup_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    cases n with
    | zero => omega
    | succ n =>
      let p : Spare K G := ⟨⟨n,by omega⟩,i⟩
      refine ⟨z (number p),Submodule.subset_span ⟨_,⟨inventory_spare p,fee_spare p⟩,rfl⟩,?_⟩
      rw [he']
      rfl
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  obtain ⟨hi,hd⟩ := mem_filter.mp i.property
  refine ⟨z i.val,Submodule.subset_span ⟨_,⟨inventory_first hi,
    (fee_first _ (mem_range.mp hi)).trans hd⟩,rfl⟩,?_⟩
  rw [he _ (mem_range.mp hi)]
  rfl

end BasisChange
end

end UnitDistance.BinaryTower.DirectGrowth
