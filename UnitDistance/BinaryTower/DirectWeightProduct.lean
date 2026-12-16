module

public import UnitDistance.BinaryTower.DirectShadow

@[expose] public section

/-! Cost comparison using only filtered spanning. When an augmentation
power has vanished, the projected count of the entire algebra supplies
the endpoint even for products whose weight exceeds the truncation. -/
namespace UnitDistance.BinaryTower.DirectGrowth
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open GroupAugmentation
open TenGrowth (k)
noncomputable section
namespace ExtendField

variable {K G : Type} [Field K] [Group G] [Algebra k K]
open Module Bill Bill.PBW Finset
open SixGrowth (seen seen_rank weighted hilbert algebra_mass)

theorem weighted_product (P : Plan) (w : ℕ → ℕ) (S : Finset ℕ) (M : ℕ) :
    P.t * total P w S ≤ Filtered.mass P.t M (fun n => (early w S n).card) +
      P.t^M * (2^S.card:ℚ) := by
  have he (n : ℕ) :
      ((early w S n).card:ℚ) = ∑ u ∈ S.powerset, if weight w u+1 ≤ n then 1 else 0 := by
    rw [← sum_filter]
    simp [early]
  have hc : (2^S.card:ℚ) = ∑ _u ∈ S.powerset, (1:ℚ) := by simp
  rw [← weight_sum,Filtered.mass,hc]
  simp_rw [he,mul_sum]
  rw [sum_comm (s:=range M),← sum_add_distrib]
  apply sum_le_sum
  intro u _
  rw [← mul_sum,Filtered.delay_sum,mul_one,← pow_succ']
  split
  · rw [sub_add_cancel]
  next hh => rw [zero_add]; exact pow_le_pow_of_le_one P.pos.le P.lt.le (by omega)

variable [Fintype G] {S : Finset ℕ} {w : ℕ → ℕ} {y : ℕ → A K G}

theorem total_limited (P : Plan) (hG : IsPGroup 2 G)
    (h : Ladder K (fun n => (power K G n).toAddSubgroup) y w S)
    (hc : 2^S.card ≤ Nat.card G) {M : ℕ} (hm : Nat.card G ≤ M) :
    (total P w S : ℝ) ≤ hilbert P G M := by
  have ht : 0 < (P.t:ℝ) := (Rat.cast_pos (K:=ℝ)).mpr P.pos
  apply le_of_mul_le_mul_left _ ht
  rw [← algebra_mass]
  have hf := (Rat.cast_le (K:=ℝ)).mpr (weighted_product P w S M)
  unfold Filtered.mass at hf
  push_cast at hf
  apply hf.trans
  rw [weighted]
  refine add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum (fun n _ =>
    mul_le_mul_of_nonneg_left (shadow h hc n) (pow_nonneg ht.le n))) ?_)
    (mul_le_mul_of_nonneg_left ?_ (pow_nonneg ht.le M))
  · exact sub_nonneg.mpr (by exact_mod_cast P.lt.le)
  have he := seen_rank (power k G) ⊤ M
  rw [top_inf_eq,power_eq_bot_of_card_le G 2 hG M hm,finrank_bot,Nat.cast_zero,add_zero,
    finrank_top,Module.finrank_eq_card_basis (MonoidAlgebra.basis G k)] at he
  rw [he]
  rw [Nat.card_eq_fintype_card] at hc
  exact_mod_cast hc

end ExtendField
end

end UnitDistance.BinaryTower.DirectGrowth
