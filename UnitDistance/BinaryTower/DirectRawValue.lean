module

public import UnitDistance.BinaryTower.DirectAgreement
public import UnitDistance.BinaryTower.RawEval

@[expose] public section

/-! Identify the stored rules with their actual Taylor coefficients.
Changing from the natural power-of-two indices of the recurrence to
relative positions reverses the alphabet about cap+j. -/
namespace UnitDistance.BinaryTower.DirectCode.Wide
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open Trace (Poly Block)
open Trace.Raw

open Trace.Raw.Code Slope

def datum (i : ℕ) : ℕ × ℕ :=
  ([(0,2),(2,7),(4,27),(6,107),(7,213),(8,425),(9,851),
    (10,1699),(10,1701),(12,6795),(12,6803),(14,27179),(13,13605),(16,108715),(15,54419)][i]?).getD (0,0)

def center (i : ℕ) := cap i + (datum i).1
def index (i : ℕ) := (datum i).2 * 2^(cap i)

def reflected (i w : ℕ) := (letters w).map (fun a => center i - a)

def aligned (T : Tree) (R : Rules) (i : ℕ) : Bool :=
  let m := cap i
  let L := pieces R i m
  match T.get (2^(center i)) (index i) m with
  | none => false
  | some p =>
    decide (index i < 2^32) &&
    (p.map letters == L.map (reflected i)) &&
    (L.all fun w => goodWord w && decide (degree i ≤ len w ∧ len w ≤ m) &&
      (letters w).all fun a => decide (a ≤ center i ∧ a ≤ maxDigit i)) &&
    ((List.range (m+1)).all fun n =>
      pieces R i n == L.filter fun w => decide (len w ≤ n))

variable {T : Tree} {R : Rules} {i : ℕ}

theorem requests (h : aligned T R i = true) :
    index i < 2^32 ∧
    (∃ p, T.get (2^(center i)) (index i) (cap i) = some p ∧
      p.map letters = (pieces R i (cap i)).map (reflected i)) ∧
    (∀ w ∈ pieces R i (cap i), Good w ∧ (degree i ≤ len w ∧ len w ≤ cap i) ∧
      ∀ a ∈ letters w, a ≤ center i ∧ a ≤ maxDigit i) ∧
    (∀ n ≤ cap i, pieces R i n =
      (pieces R i (cap i)).filter fun w => decide (len w ≤ n)) := by
  unfold aligned at h
  dsimp only at h
  cases he : T.get (2^(center i)) (index i) (cap i) with
  | none => simp [he] at h
  | some p =>
    simp only [he,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,
      goodWord,List.mem_range] at h
    refine ⟨h.1.1.1,⟨p,rfl,h.1.1.2⟩,?_,fun n hn => h.2 n (by omega)⟩
    intro w hw
    obtain ⟨⟨⟨ha,_,hb⟩,hc⟩,hd⟩ := h.1.2 w hw
    exact ⟨⟨ha,hb⟩,hc,hd⟩

theorem value_eq {A : Type} [Ring A] [CharP A 2]
    {W : ℕ → AddSubgroup A} {x : ℕ → A} (h : Correct T)
    (ha : aligned T R i = true) (g : Weights W x) :
    evaluate (fun a => x (center i - a)) (pieces R i (cap i)) -
      value (series x) (2^(center i)) (index i) ∈ W (cap i+1) := by
  obtain ⟨hu,⟨p,hp,he⟩,_⟩ := requests ha
  have hv : evaluate (fun a => x (center i - a)) (pieces R i (cap i)) = evaluate x p := by
    have hm := congrArg (List.map fun l : List ℕ => (l.map x).prod) he
    simp only [List.map_map,Function.comp_def,reflected] at hm
    exact congrArg List.sum hm.symm
  have hh := h.agrees (rank (2^(center i)) (index i)+1) _ _ _ _ (Nat.lt_succ_self _) hp
  have he' : evaluate x p =
      evaluate x (raw (rank (2^(center i)) (index i)+1) (2^(center i)) (index i) (cap i)) :=
    hh A twice (read x)
  rw [hv,he']
  exact raw_value g _ _ _ _ hu (Nat.lt_succ_self _)

end UnitDistance.BinaryTower.DirectCode.Wide
