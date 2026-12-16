module

public import UnitDistance.BinaryTower.LinearLetters
public import Mathlib.Tactic.Ring

/-! The four cuts of a length-three word give its coefficient in a product. -/
@[expose] public section

namespace UnitDistance.BinaryTower.Presentation.Cycling
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

open scoped Classical
open Module Finset
noncomputable section

namespace Cubic
variable {I : Type} (i j l : I)

theorem product_word (u v : List I) :
    coefficient [i,j,l] (word X u * word X v) =
      coefficient [] (word X u) * coefficient [i,j,l] (word X v) +
      coefficient [i] (word X u) * coefficient [j,l] (word X v) +
      coefficient [i,j] (word X u) * coefficient [l] (word X v) +
      coefficient [i,j,l] (word X u) * coefficient [] (word X v) := by
  rw [← append]
  simp only [read_word]
  rcases u with _ | ⟨a,_ | ⟨b,_ | ⟨c,u⟩⟩⟩
  · simp
  · by_cases h : i = a <;> simp [h]
  · by_cases h : i = a ∧ j = b
    · simp [h.1,h.2]
    simp only [List.cons_append,List.nil_append,List.cons.injEq]
    split_ifs <;> simp_all
  · cases v with
    | nil => simp
    | cons _ _ => cases u <;> simp

theorem product (a b : Free I) :
    coefficient [i,j,l] (a*b) =
      coefficient [] a * coefficient [i,j,l] b +
      coefficient [i] a * coefficient [j,l] b +
      coefficient [i,j] a * coefficient [l] b +
      coefficient [i,j,l] a * coefficient [] b := by
  have ha : a ∈ level X 0 := by rw [all_words]; trivial
  have hb : b ∈ level X 0 := by rw [all_words]; trivial
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨u,_,rfl⟩ := ha
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨v,_,rfl⟩ := hb
      exact product_word _ _ _ _ _
    | zero => simp
    | add b c _ _ hb hc => simp only [mul_add,map_add,hb,hc]; ring
    | smul t b _ hb => simp only [mul_smul_comm,map_smul,smul_eq_mul,hb]; ring
  | zero => simp
  | add a c _ _ ha hc => simp only [add_mul,map_add,ha,hc]; ring
  | smul t a _ ha => simp only [smul_mul_assoc,map_smul,smul_eq_mul,ha]; ring

end Cubic
end

end UnitDistance.BinaryTower.Presentation.Cycling
