module

public import UnitDistance.BinaryTower.CoinFiveChangeFox
public import UnitDistance.BinaryTower.CyclingExtend

@[expose] public section

/-! The free left row derivative. Deleting the last letter drops
the augmentation order by one. The full product rule makes sense
before and after extension of the constants. -/
namespace UnitDistance.BinaryTower.Presentation.CoinFox
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

open GroupAugmentation
open DirectGrowth.ExtendField (Vec rows)
open DirectCode (Fox)
variable {M V I : Type} [Field M] [Algebra k M] [Group V]

variable (e : Free I →ₐ[k] A M V) (v : I → Vec M V)

def lastRow : List I → Vec M V
  | [] => 0
  | i :: l => if l = [] then v i else e (X i) • lastRow l

def raw : Free I →ₗ[k] Vec M V :=
  (Finsupp.linearCombination k (fun l : FreeMonoid I => lastRow e v l.toList)).comp
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

theorem raw_word (l : List I) : raw e v (word X l) = lastRow e v l := by
  rw [monomial]
  simp [raw]

theorem raw_X (i : I) : raw e v (X i) = v i := by
  simpa only [cons,nil,mul_one,lastRow,ite_true] using raw_word e v [i]

theorem last_append (l m : List I) (hm : m ≠ []) :
    lastRow e v (l ++ m) = e (word X l) • lastRow e v m := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.cons_append,lastRow,ite_eq_right (by simp [hm]),ih,cons,map_mul,mul_smul]

variable (he : ∀ i, e (X i) ∈ power M V 1)
include he

theorem raw_mul (a b : Free I) :
    raw e v (a*b) = e a • raw e v b + augmentation M V (e b) • raw e v a := by
  have ha : a ∈ level X 0 := by rw [all_words]; trivial
  have hb : b ∈ level X 0 := by rw [all_words]; trivial
  let aug := (augmentation M V).restrictScalars k
  change _ = _ + aug (e b) • _
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l,_,rfl⟩ := ha
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨m,_,rfl⟩ := hb
      cases m with
      | nil =>
        rw [← append,raw_word,raw_word,raw_word,List.append_nil,nil,map_one,map_one,
          lastRow,smul_zero,zero_add,one_smul]
      | cons i m =>
        have hz : aug (e (X i)) = 0 := by
          have h := he i
          rw [power_one] at h
          exact h
        rw [← append,raw_word,raw_word,raw_word,last_append _ _ _ _ (by simp),cons,
          map_mul,map_mul,hz,zero_mul,zero_smul,add_zero]
    | zero => simp
    | add b c _ _ hb hc =>
      rw [mul_add,map_add,hb,hc,map_add,map_add,map_add,smul_add,add_smul,add_add_add_comm]
    | smul c b _ hb =>
      rw [mul_smul_comm,map_smul,hb,map_smul,map_smul,map_smul,smul_add,
        smul_comm c (e _),smul_assoc]
  | zero => simp
  | add a b _ _ ha hb =>
    rw [add_mul,map_add,ha,hb,map_add,map_add,add_smul,smul_add,add_add_add_comm]
  | smul c a _ ha =>
    rw [smul_mul_assoc,map_smul,ha,map_smul,map_smul,smul_add,smul_assoc,smul_comm c (aug _)]

theorem raw_order (n : ℕ) (a : Free I) (ha : a ∈ level X (n+1)) :
    raw e v a ∈ rows M V (n+1) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l,hl,rfl⟩ := ha
    rw [raw_word]
    apply DirectGrowth.ExtendField.row_anti (show n+1 ≤ l.length from hl)
    clear hl
    induction l with
    | nil => rw [lastRow]; exact Submodule.zero_mem _
    | cons i l ih =>
      rw [List.length_cons,lastRow]
      split
      · subst l
        intro j _
        rw [List.length_nil,show 0+1-1=0 by decide,power_zero]
        trivial
      · exact DirectGrowth.ExtendField.row_mul 1 _ (he i) _ _ ih
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_of_tower_mem _ c hx

end
end UnitDistance.BinaryTower.Presentation.CoinFox
