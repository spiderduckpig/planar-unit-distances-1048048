module

public import UnitDistance.BinaryTower.DirectPivot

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

namespace Ordered
variable (o : Ordered D H x L f K a w v) (p : Chart D H x u L f)
include o p

theorem seeds (hg : Antitone G) (he : ∀ n, F n ≤ (G (n+1)).toAddSubgroup)
    (h : Symbols.Realized f P) : Seeds (bundle f P) a w G v := by
  intro y hy m hm
  obtain ⟨r,hr,k,hk,rfl⟩ := unbundle hy
  change m ∈ r.2.2.2.map numberMask at hm
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hm
  obtain ⟨q,c,hc,hs,hi,_,ht,hq⟩ := h r hr l hl
  obtain ⟨z,hz,hz',hv⟩ := o.raised p G hg he hc hs hk ht
  rw [slot,hi] at hz
  rw [highest,hq] at hz'
  exact ⟨z,hz,hz',hv⟩

theorem estimate (act : Cascade a w G v) (hg : Antitone G)
    (he : ∀ n, F n ≤ (G (n+1)).toAddSubgroup)
    (h : Symbols.Realized f P) (hc : compatible f C P = true)
    (hi : Included f C J a) (hs : Finset.range 55 ⊆ S)
    (hw : ∀ i < 55, w i = directPlan.degree i) (h0 : ∀ z, v z ∈ G (Bill.shift a w z))
    (hn : ∑ i ∈ J, tD^(a i) ≤ f*(tD^2+C.total tD))
    {b : ℚ} (hb : amount f C (P.map changeRow) ≤ b) (M : ℕ) :
    Filtered.mass tD M (visible G v) ≤ b * total directPlan w S := by
  apply (repeated_price act hc hi hs hw hg h0 (o.seeds p hg he h) hn M).trans
  exact mul_le_mul_of_nonneg_right hb (Finset.prod_nonneg fun _ _ =>
    add_nonneg zero_le_one (pow_nonneg directPlan.pos.le _))

end Ordered

end

end UnitDistance.BinaryTower.DirectGrowth
