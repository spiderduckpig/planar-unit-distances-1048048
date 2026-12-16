module

public import UnitDistance.BinaryTower.DirectExact
public import UnitDistance.BinaryTower.Anchors

@[expose] public section

/-! Convert the eleven normalized coefficient lists to actual Taylor
coefficients at any common scale. The integer B keeps all offsets
nonnegative, independently of any periodicity of the alphabet. -/
namespace UnitDistance.BinaryTower.DirectCode
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open Trace (Poly)
open Trace.Raw Trace.Raw.Code Slope Slope.Weights
open Wide (datum center)
noncomputable section

variable {A : Type} [Ring A] {W : ℕ → AddSubgroup A} {x : ℕ → A} {B L : ℕ}

def flipAt (x : ℕ → A) (B a : ℕ) := x (B+7-a)

theorem flipped (g : Weights W x) (B : ℕ) : Weights W (flipAt x B) :=
  ⟨g.unit,g.anti,g.mul,fun _ => g.letters _⟩

theorem trunc_mem (g : Weights W x) (n : ℕ) (p : Poly) :
    evaluate x (p.filter fun w => decide (len w ≤ n)) - evaluate x p ∈ W (n+1) := by
  induction p with
  | nil => simp [evaluate]
  | cons a p ih =>
    by_cases ha : len a ≤ n
    · simp only [List.filter_cons,decide_eq_true_eq,ha,↓reduceIte,evaluate,
        List.map_cons,List.sum_cons,add_sub_add_left_eq_sub] at ih ⊢
      exact ih
    have hh := g.anti (show n+1 ≤ len a by omega) (read_mem g a)
    simp only [List.filter_cons,decide_eq_true_eq,ha,↓reduceIte,evaluate,List.map_cons,
      List.sum_cons] at ih ⊢
    rw [add_comm (Code.read x a),← sub_sub]
    exact (W _).sub_mem ih hh

variable [CharP A 2]

def placed (x : ℕ → A) (B L i h : ℕ) :=
  atScale (shiftLetters x (B+7-h-L-(datum i).1)) L (datum i).1 (datum i).2

theorem bounds (i : ℕ) (hi : i < 15) :
    0 < (datum i).2 ∧ (datum i).1 ≤ 16 ∧ cap i ≤ 10 := by
  have hp := List.all_eq_true.mp Wide.parameters i (List.mem_range.mpr hi)
  simp only [decide_eq_true_eq] at hp
  exact ⟨hp.1,hp.2.1,hp.2.2.1⟩

private theorem offset_bound {i h : ℕ} (hi : i < 15) (hh : h < 32 - maxDigit i) :
    h + (datum i).1 ≤ 37 := by
  have he : ∀ j : Fin 15, (datum j).1 ≤ 6 + maxDigit j := by decide +kernel
  have hj : (datum i).1 ≤ 6 + maxDigit i := he ⟨i,hi⟩
  omega

/-- The sum of the shift and the index fits since B+7 ≥ L+37. -/
theorem scale_placed (g : Weights W x) (hL : 10 ≤ L) (hB : L+30 ≤ B)
    {i h : ℕ} (hi : i < 15) (hh : h < 32 - maxDigit i) :
    placed x B L i h - value (series (shiftLetters x (B+7-h-center i)))
      (2^(center i)) (Wide.index i) ∈ W (cap i+1) := by
  obtain ⟨hm,_,hc⟩ := bounds i hi
  have hh' := offset_bound hi hh
  have hd : 2^(cap i) ∣ Wide.index i := dvd_mul_left _ _
  have hb : 0 < Wide.index i := Nat.mul_pos hm (by positivity)
  let r := B+7-h-L-(datum i).1
  have hs := (g.shifted r).scale_many hb hd (2^(center i)) (L-cap i)
  have he : shiftLetters (shiftLetters x r) (L-cap i) =
      shiftLetters x (B+7-h-center i) := by
    funext a
    unfold shiftLetters r center
    congr 1
    omega
  rw [he,← pow_add,show L-cap i+center i=L+(datum i).1 by unfold center; omega,
    show 2^(L-cap i)*Wide.index i = 2^L*(datum i).2 by
      rw [Wide.index,mul_comm (datum i).2,← mul_assoc,← pow_add,Nat.sub_add_cancel (by omega)],
    ← qc_value _ (by positivity : 0 < (2:ℕ)^(center i))] at hs
  exact g.anti (Nat.le_succ _) hs

private theorem letter_index {i h b : ℕ} (hL : 10 ≤ L) (hB : L+30 ≤ B)
    (hc : cap i ≤ 10) (hh : h + (datum i).1 ≤ 37) (hb : b ≤ center i) :
    B+7-(b+h) = center i-b+(B+7-h-center i) := by
  unfold center at hb ⊢
  omega

theorem truncated (g : Weights W x) (hL : 10 ≤ L) (hB : L+30 ≤ B)
    {i h n : ℕ} (hi : i < 15) (hh : h < 32 - maxDigit i) (hn : n ≤ cap i) :
    evaluate (fun a => flipAt x B (a+h)) (pieces rules i n) -
      placed x B L i h ∈ W (n+1) := by
  obtain ⟨_,_,hc⟩ := bounds i hi
  obtain ⟨_,_,hw,hp⟩ := Wide.requests (Wide.aligned_at i hi)
  have ht := Wide.coefficient (g.shifted (B+7-h-center i)) i hi
  let y := fun a => flipAt x B (a+h)
  have he : evaluate y (pieces rules i (cap i)) =
      evaluate (fun a => shiftLetters x (B+7-h-center i) (center i-a))
        (pieces rules i (cap i)) := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro a ha
    apply congrArg List.prod
    apply List.map_congr_left
    intro b hb
    have hb' := ((hw _ ha).2.2 b hb).1
    exact congrArg x (letter_index hL hB hc (offset_bound hi hh) hb')
  rw [← he] at ht
  have hs := (W _).sub_mem ht (scale_placed g hL hB hi hh)
  rw [sub_sub_sub_cancel_right] at hs
  have gy : Weights W y := (flipped g B).shifted h
  have hz := (W _).add_mem (trunc_mem gy n (pieces rules i (cap i)))
    (g.anti (Nat.add_le_add_right hn 1) hs)
  rw [sub_add_sub_cancel,← hp n hn] at hz
  exact hz

end

end UnitDistance.BinaryTower.DirectCode
