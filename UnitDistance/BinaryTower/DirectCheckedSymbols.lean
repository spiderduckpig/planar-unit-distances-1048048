module

public import UnitDistance.BinaryTower.DirectSymbols
public import UnitDistance.BinaryTower.DirectCoverage

@[expose] public section

namespace UnitDistance.BinaryTower.DirectCode.Symbols
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

def verified (f : ℕ) (c : Certificate) :=
  match book[c.number]? with
  | none => false
  | some q => valid c q f

def covers (f : ℕ) (L : List Row) (C : List Certificate) : Bool :=
  L.all fun x => x.2.2.2.all fun m =>
    C.any fun c =>
      match book[c.number]? with
      | none => false
      | some q => accepts f x m q

theorem realized {f : ℕ} {L : List Row} {C : List Certificate}
    (hc : C.all (verified f) = true) (hl : covers f L C = true) : Realized f L := by
  intro x hx m hm
  simp only [covers,List.all_eq_true,List.any_eq_true] at hl
  obtain ⟨c,hc',he⟩ := hl x hx m hm
  have hv := List.all_eq_true.mp hc c hc'
  unfold verified at hv
  cases hq : book[c.number]? with
  | none => simp [hq] at hv
  | some q =>
    simp only [hq] at hv
    simp only [hq,accepts,Bool.and_eq_true,decide_eq_true_eq] at he
    exact ⟨q,c,checked q (List.mem_of_getElem? hq),hv,he.1⟩

end UnitDistance.BinaryTower.DirectCode.Symbols
