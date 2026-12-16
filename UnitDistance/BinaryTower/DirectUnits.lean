module

public import UnitDistance.BinaryTower.DirectDigits
public import UnitDistance.BinaryTower.DirectClasses

@[expose] public section

/-! All 31 nonempty products in the proposed unit basis are nonsquares. -/
namespace UnitDistance.BinaryTower.Direct
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open NumberField Polynomial
noncomputable section

def smallUnit (i : Fin 5) : V := ![minus,m,u1,u2,u3] i
def smallDigit (i : Fin 5) : V := ![digit0,digit1,digit2,digit3,digit4] i

theorem small_isUnit (i : Fin 5) : IsUnit ((smallUnit i).ev root) := by
  fin_cases i
  · simp [smallUnit,minus,V.ev_C]
  all_goals rw [← Ideal.span_singleton_eq_top,← Ideal.absNorm_eq_one_iff,Ideal.absNorm_span_singleton]
  · exact congrArg Int.natAbs norm_m
  · exact congrArg Int.natAbs norm_u1
  · exact congrArg Int.natAbs norm_u2
  · exact congrArg Int.natAbs norm_u3

def unitA (i : Fin 5) : (𝓞 A)ˣ := (small_isUnit i).unit

theorem val_unitA (i : Fin 5) : (unitA i).val = (smallUnit i).ev root := rfl

theorem case_digit (i : Fin 5) :
    red (unitA i).val ^ 465 = 1+2*red ((smallDigit i).ev root) := by
  rw [val_unitA,V.map_ev,V.map_ev]
  have h : H (red root) = 0 := by rw [← map_H,eq_root,map_zero]
  have hp : ((4:ℕ):R4) = 0 := by simpa using four_zero
  fin_cases i
  · exact power_minus h hp
  · exact power_m h hp
  · exact power_u1 h hp
  · exact power_u2 h hp
  · exact power_u3 h hp

theorem sum_digit (s : Finset (Fin 5)) :
    red (∏ i ∈ s, unitA i).val ^ 465 = 1+2*red (∑ i ∈ s, (smallDigit i).ev root) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,Units.val_mul,map_mul,mul_pow,case_digit,ih,
      two_product four_zero,map_add]

theorem sep_even {v w : V} (h : (v.mul w).rem 2 = dyad4.rem 2) : ¬ 2 ∣ v.ev root := by
  intro h₀
  apply not_even
  let f := Ideal.Quotient.mk (Ideal.span {(2:𝓞 A)})
  have hx : H (f root) = 0 := by rw [← map_H,eq_root,map_zero]
  have hp : ((2:ℕ):(_ ⧸ Ideal.span {(2:𝓞 A)})) = 0 := by
    rw [← map_natCast f,Nat.cast_ofNat]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have e := V.modular hx hp h
  have hz : f (v.ev root) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h₀)
  rw [V.map_ev] at hz
  rw [V.ev_rem _ hp,hz,zero_mul] at e
  rw [← Ideal.mem_span_singleton,← Ideal.Quotient.eq_zero_iff_mem]
  change f (dyad4.ev root) = 0
  rw [V.map_ev,← e]

def selected (s : Finset (Fin 5)) (i : Fin 5) : Bool := decide (i ∈ s)

theorem selected_some {s : Finset (Fin 5)} (h : s.Nonempty) :
    (selected s 0 || selected s 1 || selected s 2 || selected s 3 || selected s 4) = true := by
  obtain ⟨i,hi⟩ := h
  fin_cases i <;> simp_all [selected]

theorem combo_eq (s : Finset (Fin 5)) :
    (combo (selected s 0) (selected s 1) (selected s 2) (selected s 3) (selected s 4)).ev root =
      ∑ i ∈ s, (smallDigit i).ev root := by
  have h : ∑ i ∈ s, (smallDigit i).ev root =
      ∑ i : Fin 5, if i ∈ s then (smallDigit i).ev root else 0 := by
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  rw [h]
  simp only [Fin.sum_univ_succ]
  simp [combo,selected,chooseDigit,V.ev_add,apply_ite (fun v : V => v.ev root),
    V.ev_C,smallDigit,add_assoc]

theorem independent {s : Finset (Fin 5)} (hs : s.Nonempty) :
    ¬ IsSquare (∏ i ∈ s, unitA i) := by
  rintro ⟨y,hy⟩
  have hs' : IsSquare (∏ i ∈ s, unitA i).val := ⟨y.val,by rw [hy,Units.val_mul]⟩
  obtain ⟨w,hw⟩ := separator _ _ _ _ _ (selected_some hs)
  apply sep_even hw
  rw [combo_eq]
  exact digit_zero (sum_digit s) hs'

end

end UnitDistance.BinaryTower.Direct
