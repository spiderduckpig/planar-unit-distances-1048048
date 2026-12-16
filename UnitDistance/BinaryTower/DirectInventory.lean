module

public import UnitDistance.BinaryTower.DirectComplement

@[expose] public section

/-! One common weight function and one finite set of indices serve
all prescribed rotations. Its cardinality is charged to the successive
binary dimension subgroup indices. -/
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
open scoped Classical

abbrev Spare (K G : Type) [Field K] [Group G] [Fintype G] :=
  Σ i : Fin (Nat.card G), Fin (extra K G (i.val+1))

def number (p : Spare K G) := 55 + ((Fintype.equivFin (Spare K G)) p).val

theorem number_inj : Function.Injective (number (K:=K) (G:=G)) := by
  intro p q h
  exact (Fintype.equivFin _).injective (Fin.ext (Nat.add_left_cancel h))

def inventory (K G : Type) [Field K] [Group G] [Fintype G] :=
  range 55 ∪ (univ : Finset (Spare K G)).image number

def fees (K G : Type) [Field K] [Group G] [Fintype G] :=
  Function.extend (number (K:=K) (G:=G)) (fun p => p.1.val+1) directPlan.degree

theorem fixed {Z : Type} (u : Spare K G → Z) (v : ℕ → Z) {i : ℕ} (hi : i < 55) :
    Function.extend number u v i = v i := by
  apply Function.extend_apply'
  rintro ⟨p,rfl⟩
  unfold number at hi
  omega

theorem fee_first (i : ℕ) (hi : i < 55) : fees K G i = directPlan.degree i :=
  fixed _ _ hi

theorem fee_spare (p : Spare K G) : fees K G (number p) = p.1.val+1 :=
  number_inj.extend_apply _ _ _

theorem inventory_first : range 55 ⊆ inventory K G := subset_union_left

theorem inventory_spare (p : Spare K G) : number p ∈ inventory K G :=
  mem_union_right _ (mem_image_of_mem _ (mem_univ p))

theorem fee_pos (i : ℕ) (hi : i ∈ inventory K G) : 0 < fees K G i := by
  rcases mem_union.mp hi with hi|hi
  · rw [fee_first _ (mem_range.mp hi),Plan.degree]
    split_ifs <;> decide
  obtain ⟨p,_,rfl⟩ := mem_image.mp hi
  rw [fee_spare]
  omega

theorem sum_block {N : ℕ} (hN : 4 ≤ N) :
    (∑ i ∈ range N, (block (i+1)).card) = 55 := by
  induction N, hN using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    have he : block (n+1) = ∅ := by
      ext i
      simp only [block,mem_filter,mem_range,notMem_empty,iff_false,not_and]
      intro hi
      rw [Plan.degree]
      split_ifs <;> omega
    rw [sum_range_succ,ih,he,card_empty,add_zero]

theorem inventory_size (h : Initial y) (hN : 4 ≤ Nat.card G) :
    (inventory K G).card = ∑ i ∈ range (Nat.card G), finrank K (grade K G (i+1)) := by
  have hd : Disjoint (range 55) ((univ : Finset (Spare K G)).image number) := by
    rw [Finset.disjoint_left]
    intro i hi hm
    obtain ⟨p,_,rfl⟩ := mem_image.mp hm
    have hh := mem_range.mp hi
    unfold number at hh
    omega
  rw [inventory,card_union_of_disjoint hd,card_range,card_image_of_injective _ number_inj,
    card_univ,Fintype.card_sigma]
  simp only [Fintype.card_fin,← h.dimensions]
  rw [sum_add_distrib,sum_block hN,add_comm]
  exact congrArg (· + 55) (Fin.sum_univ_eq_sum_range (fun n => extra K G (n+1)) _)

theorem budget [Algebra k K] (h : Initial y) (hG : IsPGroup 2 G) (hN : 2 ≤ Nat.card G) :
    2^(inventory K G).card ≤ Nat.card G := by
  have large : 4 ≤ Nat.card G := by
    have h₁ : (block 1).card = 7 := by decide +kernel
    have h₂ : 2 ≤ finrank K (grade K G (0+1)) := by
      rw [zero_add,← h.dimensions 1,h₁]
      omega
    have hs := Finset.single_le_sum (f:=fun i : ℕ => finrank K (grade K G (i+1)))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (show 0 < Nat.card G by omega))
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (h₂.trans hs)).trans
      (total_grade (K:=K) hG)
  rw [inventory_size h large]
  exact total_grade hG

end BasisChange
end

end UnitDistance.BinaryTower.DirectGrowth
