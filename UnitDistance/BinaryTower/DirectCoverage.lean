module

public import UnitDistance.BinaryTower.DirectBook
public import UnitDistance.BinaryTower.DirectColumn

@[expose] public section

/-! Match every claimed discount to an identity using only the
labels available at that cutoff. A witness of greater depth also pays
for every smaller depth with the same leading mask. -/
namespace UnitDistance.BinaryTower.DirectCode
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open DirectGrowth
set_option maxRecDepth 32000
set_option maxHeartbeats 100000000

def covers (f : ℕ) (L : List Row) (C : List Identity) : Bool :=
  L.all fun x => x.2.2.2.all fun m => C.any (accepts f x m)

theorem covers8 : covers 8 discounts8 book = true := by decide +kernel
theorem covers10 : covers 10 discounts10 book = true := by decide +kernel

def Realized (f : ℕ) (L : List Row) (R : Rules) : Prop :=
  ∀ x ∈ L, ∀ m ∈ x.2.2.2, ∃ q : Identity,
    q.check R = true ∧ q.supports f = true ∧ column q.tag = x.1 ∧
    degree q.tag = x.2.2.1 ∧ q.start + x.2.1 ≤ q.limit+1 ∧ q.mask = m

theorem realized {R : Rules} {C : List Identity} {L : List Row} {f : ℕ}
    (h : Checked R C) (hc : covers f L C = true) : Realized f L R := by
  intro x hx m hm
  simp only [covers, List.all_eq_true, List.any_eq_true, accepts, Bool.and_eq_true,
    decide_eq_true_eq] at hc
  obtain ⟨q,hq,he,ha⟩ := hc x hx m hm
  exact ⟨q,h q hq,ha,he⟩

theorem realized8 : Realized 8 discounts8 rules := realized checked covers8

theorem realized10 : Realized 10 discounts10 rules := realized checked covers10

theorem wrong_side :
    (available 10 10 || available 8 9) = false ∧
    (available 8 10 && available 10 9) = true ∧
    (available 10 15 || available 8 15) = false := by decide +kernel

end UnitDistance.BinaryTower.DirectCode
