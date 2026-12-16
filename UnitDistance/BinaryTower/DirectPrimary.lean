module

public import UnitDistance.BinaryTower.DirectCoordinates

@[expose] public section

/-! The primary coordinate has the calculated leading product modulo
one more filtration step, even after the Frobenius power is restored. -/
namespace UnitDistance.BinaryTower.DirectCode
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open Slope Slope.Weights Trace.Raw
open Wide (datum)
noncomputable section

variable {A : Type} [Ring A] {x y : ℕ → A} {u : A} {f L B : ℕ}
open Trace.Raw.Code Symbols

variable {W : ℕ → AddSubgroup A}
variable {R V : Type} [Ring R] [AddCommGroup V] [Module R V]
    {F : ℕ → AddSubgroup V}
variable {H : ℕ → AddSubgroup R} {D : Fox W F R}

theorem ev_head (D : Fox W F R) (x : ℕ → A) (B : ℕ) (q : Identity) :
    D.ev (evaluate (flipAt x B) q.head) = evaluate (flipAt (D.ev ∘ x) B) q.head := by
  simp only [evaluate,map_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w _
  simp only [Function.comp_apply,Code.read,map_list_prod,List.map_map]
  rfl

def localBasis (D : Fox W F R) (x : ℕ → A) (L f i k : ℕ) :=
  seven (D.ev ∘ x) (origin L f i k) f i

namespace Chart
variable (p : Chart D H x u L f)
include p

theorem head_order (B : ℕ) {q : Identity} (hc : q.check rules = true) :
    evaluate (flipAt (D.ev ∘ x) B) q.head ∈ H (q.start-degree q.tag) := by
  simp only [Identity.check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hc
  apply AddSubgroup.list_sum_mem
  intro y hy
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hy
  have := (hc.1.1.2 w hw).2.1
  rw [show q.start-degree q.tag=len w by omega]
  exact read_mem (flipped p.image B) w

theorem leading_term [CharP R 2] {q : Identity} {c : Certificate}
    (hc : q.check rules = true) (h : valid c q f = true) (k : ℕ) :
    primary D x u (origin L f q.tag k) q - terms (localBasis D x L f q.tag k) q c ∈
      H (q.start-degree q.tag+1) := by
  have hf := p.dyad
  have hh := in_target p.image p.large (p.far q.tag k) hf p.cycle p.squares hc h
  have he := (H _).add_mem
    (p.image.mul (p.head_order (origin L f q.tag k) hc) (p.power_first 8)) hh
  rw [mul_sub,mul_one,sub_add_sub_cancel] at he
  rw [primary,ev_head]
  exact he

end Chart

theorem allowed {f i : ℕ} (hi : available f i = true) :
    i < 15 := by
  simp only [available,decide_eq_true_eq] at hi
  exact hi.2.1

theorem earlier_column {f i j k m : ℕ} (hf : f = 8 ∨ f = 10)
    (hi : available f i = true) (hj : available f j = true)
    (hij : i < j) (hk : k < f) : column i * f + k < column j * f + m := by
  have he : ∀ a b : Fin 15, available f a = true → available f b = true →
      a.val < b.val → column a < column b := by
    rcases hf with rfl|rfl <;> decide +kernel
  have hh : column i < column j :=
    he ⟨i,allowed hi⟩ ⟨j,allowed hj⟩ hi hj hij
  have ht := Nat.mul_le_mul_right f (Nat.succ_le_of_lt hh)
  rw [Nat.succ_mul] at ht
  omega

end

end UnitDistance.BinaryTower.DirectCode
