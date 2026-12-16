module

public import UnitDistance.BinaryTower.DirectOffsets
public import UnitDistance.BinaryTower.DirectValues

@[expose] public section

/-! Read a checked identity as a noncommutative polynomial identity
over every ring of characteristic two. Both length and translation
bounds are discharged from the checked dictionary. -/
namespace UnitDistance.BinaryTower.DirectCode
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open Trace (Poly)
open Trace.Raw Trace.Raw.Code

variable {A : Type} [Ring A] (x : ℕ → A)

def termValue (n u i h v : ℕ) :=
  Code.read x u * evaluate (fun a => x (a+h)) (pieces rules i (n-(len u + len v))) *
    Code.read x v

theorem head_offset (i : ℕ) : 7 < 32 - maxDigit i := by
  unfold maxDigit
  split_ifs <;> decide

private theorem no_carry {i h a : ℕ} (hh : h < 32 - maxDigit i)
    (ha : a ≤ maxDigit i) : a+h < 32 := by
  omega

theorem eval_multiple {n u i h v : ℕ} (hu : goodWord u = true) (hv : goodWord v = true)
    (hi : i < 15) (hh : h < 32 - maxDigit i) (hc : n ≤ len u + cap i + len v) :
    evaluate x (multiple rules n u i h v) = termValue x n u i h v := by
  apply evaluate_multiple x (h := h) (word_ok hu) (word_ok hv)
  obtain ⟨_,_,hw,hp⟩ := Wide.requests (Wide.aligned_at i hi)
  rw [hp _ (by omega)]
  intro w h
  have he := hw w (List.mem_filter.mp h).1
  exact ⟨he.1,fun a ha => no_carry hh (he.2.2 a ha).2⟩

theorem eval_flat {B : Type} (l : List B) (f : B → Poly) :
    evaluate x (l.flatMap f) = (l.map fun b => evaluate x (f b)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons,evaluate_append,ih,List.map_cons,List.sum_cons]

theorem exact_identity [CharP A 2] {q : Identity} (h : q.check rules = true) :
    (q.head.map (fun u => termValue x q.limit u q.tag 7 1)).sum +
      (q.rest.map (fun a => termValue x q.limit (left a) (row a) (shift a) (right a))).sum =
        0 := by
  have he : evaluate x (q.expand rules) = 0 := Identity.sound Slope.twice (Code.read x) h
  simp only [Identity.check, Identity.acceptable, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at h
  rw [Identity.expand,evaluate_append,eval_flat,eval_flat] at he
  refine Eq.trans ?_ he
  congr 1
  · apply congrArg List.sum
    apply List.map_congr_left
    intro a ha
    obtain ⟨hu,_,hc⟩ := h.1.1.2 a ha
    exact (eval_multiple x hu (by decide) h.1.1.1.2.2.1 (head_offset q.tag) (by omega)).symm
  · apply congrArg List.sum
    apply List.map_congr_left
    intro a ha
    obtain ⟨⟨⟨hu,hv⟩,hi,hh,_,hc⟩,_⟩ := h.1.2 a ha
    exact (eval_multiple x hu hv hi hh hc).symm

end UnitDistance.BinaryTower.DirectCode
