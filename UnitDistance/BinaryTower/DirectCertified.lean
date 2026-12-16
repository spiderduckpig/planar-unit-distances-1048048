module

public import UnitDistance.BinaryTower.DirectEstimate
public import UnitDistance.BinaryTower.DirectLeaders

@[expose] public section

/-! Apply the checked word identities and the certificate lists to
both sites at once, including every rotation and every superset. -/
namespace UnitDistance.BinaryTower.DirectGrowth
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open Bill DirectCode DirectCode.Symbols
open Trace.Raw (len)
noncomputable section

variable {A R V : Type} [Ring A] [Ring R] [AddCommGroup V] [Module R V]
variable {W : ℕ → AddSubgroup A} {H : ℕ → AddSubgroup R} {F : ℕ → AddSubgroup V}
variable {x : ℕ → A} {L f : ℕ} {u : A} {D : Fox W F R}
variable {K : Type} [Field K] [Module K V] {J S : Finset ℕ}
variable {a w : ℕ → ℕ} {v : Col J S → V}
open Filtered

variable [CharP A 2] [CharP R 2] {G : ℕ → Submodule K V} {C : Cut} {P : List Row}

theorem actual_8 (o : Ordered D H x L 8 K a w v) (p : Chart D H x u L 8)
    (act : Cascade a w G v) (hg : Antitone G) (he : ∀ n, F n ≤ (G (n+1)).toAddSubgroup)
    (hi : Included 8 cut8 J a) (hs : Finset.range 55 ⊆ S)
    (hw : ∀ i < 55, w i = directPlan.degree i) (h0 : ∀ z, v z ∈ G (Bill.shift a w z))
    (hn : ∑ i ∈ J, tD^(a i) ≤ (8:ℕ)*(tD^2+cut8.total tD)) (M : ℕ) :
    Filtered.mass tD M (visible G v) ≤ A8 * total directPlan w S :=
  o.estimate p act hg he symbols8 repeated_8 hi hs hw h0 hn
    (reordered_8.le.trans cap_8.le) M

theorem actual_10 (o : Ordered D H x L 10 K a w v) (p : Chart D H x u L 10)
    (act : Cascade a w G v) (hg : Antitone G) (he : ∀ n, F n ≤ (G (n+1)).toAddSubgroup)
    (hi : Included 10 cut10 J a) (hs : Finset.range 55 ⊆ S)
    (hw : ∀ i < 55, w i = directPlan.degree i) (h0 : ∀ z, v z ∈ G (Bill.shift a w z))
    (hn : ∑ i ∈ J, tD^(a i) ≤ (10:ℕ)*(tD^2+cut10.total tD)) (M : ℕ) :
    Filtered.mass tD M (visible G v) ≤ A10 * total directPlan w S :=
  o.estimate p act hg he symbols10 repeated_10 hi hs hw h0 hn
    (reordered_10.le.trans cap_10.le) M

theorem test8 : Test cut8 8 discounts8 A8 :=
  ⟨slots8.2,repeated_8,symbols8,reordered_8.le.trans cap_8.le⟩

theorem test10 : Test cut10 10 discounts10 A10 :=
  ⟨slots10.2,repeated_10,symbols10,reordered_10.le.trans cap_10.le⟩

end

end UnitDistance.BinaryTower.DirectGrowth
