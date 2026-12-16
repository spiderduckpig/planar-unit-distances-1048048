module

public import UnitDistance.BinaryTower.JetFour
public import UnitDistance.BinaryTower.StripJetDescent

/-! Set the clock letter to zero. Each orbit letter becomes a single free
letter indexed by its residue. A relation word can then contribute only at
a contiguous position, even with arbitrary multipliers on both sides. -/

@[expose] public section

namespace UnitDistance.BinaryTower.Presentation.Cycling
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

open Slope Slope.Weights
noncomputable section

namespace Quartic
open DirectGrowth.Jet (QuadOK square4 cubic4 quartic4)

open scoped Classical

variable {d H a b c e : ℕ}
local notation "I" => Fin (d+2)

def eraseClock (d : ℕ) : Free (Fin (d+2)) →ₐ[k] Free ℕ :=
  eval (fun i => if i.val < d+1 then X i.val else 0)

theorem erase_letter (i : ℕ) :
    eraseClock d (orbit H X i) = X (i%(d+1)) := by
  have h : ¬ d < i % (d+1) := Nat.not_lt.mpr (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos d)))
  simp [orbit,clock,eraseClock,idx,h]

theorem erase_level {n : ℕ} {v : Free I} (hv : v ∈ level X n) :
    eraseClock d v ∈ level X n := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨l,hl,rfl⟩ := hv
    change n ≤ l.length at hl
    have hh : eraseClock d (word X l) ∈ level X l.length := by
      clear hl
      induction l with
      | nil => rw [nil,map_one]; exact unit X
      | cons i l ih =>
        rw [cons,map_mul,List.length_cons,add_comm]
        have hi : eraseClock d (X i) ∈ level X 1 := by
          rw [eraseClock,eval_X]
          split
          · exact letter X _
          · exact Submodule.zero_mem _
        exact mul hi ih
    exact down X hl hh
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul t x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

def target (d a b c e : ℕ) := [a%(d+1),b%(d+1),c%(d+1),e%(d+1)]

theorem miss (h : QuadOK (d+1) a b c e) (u v : List ℕ) {w : List ℕ}
    (hw : w ∈ square4 ++ cubic4 ++ quartic4) (s : ℕ) :
    target d a b c e ≠ (u ++ w.map (fun i => (i+s)%(d+1))) ++ v := by
  intro he
  have hl := congrArg List.length he
  simp only [target,List.length_cons,List.length_nil,List.length_append,List.length_map] at hl
  apply h w hw u.length (List.mem_range.mpr (by omega)) (s%(d+1))
    (List.mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos d)))
  change ((target d a b c e).drop u.length).take w.length = _
  have hd (l t : List ℕ) : (l ++ t).drop l.length = t := by
    induction l with
    | nil => simp
    | cons x l ih => simp [ih]
  rw [he,List.append_assoc,hd]
  have ht (w : List ℕ) : ((w ++ v).take w.length) = w := by
    induction w with
    | nil => simp
    | cons x l ih => simp [ih]
  simpa only [List.length_map,Nat.add_mod_mod] using ht (w.map (fun i => (i+s)%(d+1)))

theorem killed_word (h : QuadOK (d+1) a b c e) (x y : Free ℕ) {w : List ℕ}
    (hw : w ∈ square4 ++ cubic4 ++ quartic4) (s : ℕ) :
    coefficient (target d a b c e)
      (x * word (fun i => X ((i+s)%(d+1))) w * y) = 0 := by
  have hx : x ∈ level X 0 := by rw [all_words]; trivial
  have hy : y ∈ level X 0 := by rw [all_words]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u,_,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v,_,rfl⟩ := hy
      have he : word (fun i => X ((i+s)%(d+1))) w =
          word X (w.map (fun i => (i+s)%(d+1))) := by
        rw [word,word,List.map_map]; rfl
      rw [he,← append,← append,read_word,ite_eq_right (miss h u v hw s)]
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add,map_add,hx,hy,add_zero]
    | smul t x _ hx => rw [mul_smul_comm,map_smul,hx,smul_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul,add_mul,map_add,hx,hy,add_zero]
  | smul t x _ hx => rw [smul_mul_assoc,smul_mul_assoc,map_smul,hx,smul_zero]

theorem killed_deep (x y : Free ℕ) {v : Free ℕ} (hv : v ∈ level X 5) :
    coefficient (target d a b c e) (x * v * y) = 0 := by
  have hx : x ∈ level X 0 := by rw [all_words]; trivial
  have hy : y ∈ level X 0 := by rw [all_words]; trivial
  have ht : level X 5 ≤ LinearMap.ker (coefficient (target d a b c e)) :=
    coefficient_zero (by simp [target])
  have h : x * v * y ∈ level X (0 + 5 + 0) := mul (mul hx hv) hy
  exact LinearMap.mem_ker.mp (ht h)

end Quartic
end

end UnitDistance.BinaryTower.Presentation.Cycling
