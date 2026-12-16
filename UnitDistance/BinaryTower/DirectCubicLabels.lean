module

public import UnitDistance.BinaryTower.StripJetScale

@[expose] public section

/-! Exactly the square and one orbit of cubic relations can contribute
through degree three. At degree four exactly one new orbit appears.
Periodicity controls every higher level. -/

namespace UnitDistance.BinaryTower.Presentation.Cycling
set_option autoImplicit false
set_option maxHeartbeats 4500000
open DirectGrowth

def CubicLabels (C : Cut) : Prop :=
  ∀ j m, label C 3 j m → weight j m < 4 → (j=0 ∧ m=2) ∨ (j=2 ∧ m=7)

theorem cubic_labels (C : Cut) (hc : C.firstBound = true) (hg : 5 ≤ C.gain)
    (h : C.early.all (fun p => decide (ones p.2 ≤ 3 → p.1=2 ∧ p.2=7)) = true) :
    CubicLabels C := by
  intro j m hl hw
  rcases hl with hs | ⟨hj,hm,h₁,h₂,_⟩
  · exact .inl hs
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [weight,ite_eq_right hj.ne'] at hw
  have hi := (C.early_iff hc hg n m).2 ⟨hm,h₁,h₂,by omega⟩
  have he := of_decide_eq_true (List.all_eq_true.mp h _ hi)
  exact .inr (he (Nat.le_of_lt_succ hw))

theorem cubic8 : CubicLabels cut8 :=
  cubic_labels cut8 small_terms.1 (by decide) (by decide +kernel)

theorem cubic10 : CubicLabels cut10 :=
  cubic_labels cut10 small_terms.2 (by decide) (by decide +kernel)

def QuarticLabels (C : Cut) : Prop :=
  ∀ j m, label C 4 j m → weight j m < 5 →
    (j=0 ∧ m=2) ∨ (j=2 ∧ m=7) ∨ (j=4 ∧ m=27)

theorem quartic_labels (C : Cut) (hc : C.firstBound = true) (hg : 5 ≤ C.gain)
    (h : C.early.all (fun p => decide
      (ones p.2 ≤ 4 → (p.1=2 ∧ p.2=7) ∨ (p.1=4 ∧ p.2=27))) = true) :
    QuarticLabels C := by
  intro j m hl hw
  rcases hl with hs | ⟨hj,hm,h₁,h₂,_⟩
  · exact .inl hs
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [weight,ite_eq_right hj.ne'] at hw
  have hi := (C.early_iff hc hg n m).2 ⟨hm,h₁,h₂,by omega⟩
  have he := of_decide_eq_true (List.all_eq_true.mp h _ hi)
  exact .inr (he (Nat.le_of_lt_succ hw))

theorem quartic8 : QuarticLabels cut8 :=
  quartic_labels cut8 small_terms.1 (by decide) (by decide +kernel)

theorem quartic10 : QuarticLabels cut10 :=
  quartic_labels cut10 small_terms.2 (by decide) (by decide +kernel)

end UnitDistance.BinaryTower.Presentation.Cycling
