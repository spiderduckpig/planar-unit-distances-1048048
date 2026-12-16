module

public import UnitDistance.BinaryTower.DirectSymbolValue
public import UnitDistance.BinaryTower.DirectDifferential

@[expose] public section

/-! Word evaluations in a filtered ring. Tangent changes and adjacent
repeated letters both buy one further filtration step. The latter follows
from the actual degree-two equation at each translated origin. -/
namespace UnitDistance.BinaryTower.DirectCode.Symbols
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open Trace.Raw Trace.Raw.Code Slope

variable {A : Type} [Ring A] {H : ℕ → AddSubgroup A} {x : ℕ → A}

theorem word_order (g : Weights H x) (w : Word) :
    wordValue x w ∈ H w.length := by
  induction w with
  | nil => exact g.unit
  | cons a w ih =>
    rw [List.length_cons,Nat.add_comm]
    exact g.mul (g.letters a) ih

theorem same_word (g : Weights H x) (w : Word) (y : ℕ → A)
    (hy : ∀ a ∈ w, y a - x a ∈ H 2) :
    wordValue y w - wordValue x w ∈ H (w.length+1) := by
  induction w with
  | nil => simp [wordValue]
  | cons a w ih =>
    have ha := hy a (by simp)
    have ht := ih (fun b hb => hy b (List.mem_cons_of_mem _ hb))
    have he : y a ∈ H 1 := by
      simpa using (H 1).add_mem (g.anti (by decide : 1 ≤ 2) ha) (g.letters a)
    have hh := (H (1+(w.length+1))).add_mem (g.mul he ht)
      (g.anti (show 1+(w.length+1) ≤ 2+w.length by omega) (g.mul ha (word_order g w)))
    rw [mul_sub,sub_mul,sub_add_sub_cancel,Nat.add_comm 1] at hh
    exact hh

theorem repeated_order (g : Weights H x) (hx : ∀ i, x i * x i ∈ H 3)
    (w : Word) (h : repeated w = true) : wordValue x w ∈ H (w.length+1) := by
  match w with
  | [] | [_] => contradiction
  | a::b::l =>
    simp only [repeated,Bool.or_eq_true,beq_iff_eq] at h
    rcases h with rfl | ht
    · change x a * (x a * wordValue x l) ∈ H (l.length+1+1+1)
      rw [← mul_assoc,show l.length+1+1+1=3+l.length by omega]
      exact g.mul (hx a) (word_order g l)
    · change x a * wordValue x (b::l) ∈ H ((b::l).length+1+1)
      rw [Nat.add_comm _ 1]
      exact g.mul (g.letters a) (repeated_order g hx _ ht)

variable [CharP A 2]

theorem tangent_square (g : Weights H x) {L B : ℕ} (hL : 10 ≤ L) (hB : L+30 ≤ B)
    (hz : placed x B L 0 7 = 0) : x B * x B ∈ H 3 := by
  have ht := truncated g hL hB (i:=0) (h:=7) (n:=2) (by decide) (by decide) (by decide)
  rw [hz,sub_zero,show pieces rules 0 2 = [1024] by decide +kernel] at ht
  simpa only [evaluate,Code.read,show letters 1024 = [0,0] by decide +kernel,
    List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    List.sum_cons,List.sum_nil,add_zero,flipAt,Nat.add_sub_cancel] using ht

theorem clears_order (g : Weights H x) (hx : ∀ i, x i * x i ∈ H 3)
    {n d : ℕ} {p : Poly} (h : clears n p = true)
    (he : ∀ w ∈ p, d ≤ w.length) : polyValue x p ∈ H (d+1) := by
  induction n generalizing p with
  | zero =>
    simp only [clears,List.isEmpty_iff] at h
    rw [h]
    exact (H _).zero_mem
  | succ n ih =>
    cases p with
    | nil => exact (H _).zero_mem
    | cons a l =>
      change wordValue x a + polyValue x l ∈ H (d+1)
      have hl : ∀ w ∈ l, d ≤ w.length := fun w hw => he w (List.mem_cons_of_mem _ hw)
      rw [clears] at h
      split at h
      next ha =>
        exact (H _).add_mem (g.anti (Nat.add_le_add_right (he a (by simp)) 1)
          (repeated_order g hx a ha)) (ih h hl)
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      have hz : polyValue x l = wordValue x a + polyValue x (l.erase a) :=
        ((List.perm_cons_erase h.1).map (wordValue x)).sum_eq
      rw [hz,← add_assoc,Slope.twice,zero_add]
      exact ih h.2 (fun w hw => hl _ (List.mem_of_mem_erase hw))

end UnitDistance.BinaryTower.DirectCode.Symbols
