module

public import UnitDistance.BinaryTower.DirectMatch

@[expose] public section

/-! Construct all three ordered spanning properties and the propagation
operators from filtered algebra bases chosen separately at each slot. -/
namespace UnitDistance.BinaryTower.DirectGrowth
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open Bill Bill.PBW Finset
noncomputable section

variable {K R V : Type} [Field K] [Ring R] [Algebra K R]
variable [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower K R V]
    [SMulCommClass R K V]
variable {H : ℕ → AddSubgroup R} {S J : Finset ℕ} {w : ℕ → ℕ}
    {y : ℕ → R} {d n : ℕ}
open DirectCode DirectCode.Symbols

variable {A : Type} [Ring A] {W : ℕ → AddSubgroup A} {F : ℕ → AddSubgroup V}
    {D : Fox W F R} {x : ℕ → A} {L f : ℕ} {u : A} {a : ℕ → ℕ}
    {Y : ℕ → ℕ → R} {b : ℕ → V}

omit [Algebra K R] [IsScalarTower K R V] in
theorem earlier_short {j : ℕ} (hj : j ∈ J) (d n : ℕ) {t : Key}
    (hd : t.filtration=d+a j) (ht : t.slot=j) (hn : n ≤ t.factors) :
    earlier (operations K V (Y j)) w S (b j) d n ≤
      earlierSpan (J:=J) (S:=S) (K:=K) a w (family K Y b) t := by
  apply Submodule.span_le.mpr
  rintro _ ⟨s,⟨hs,hh⟩,rfl⟩
  apply Submodule.subset_span
  let z : Col J S := (⟨j,hj⟩,⟨s,mem_powerset.mpr hs⟩)
  refine ⟨z,show (orderKey a w z).lt t from ?_,rfl⟩
  rcases hh with hl|⟨he,hc⟩
  · exact .inl (show a j+weight w s>t.filtration by omega)
  exact .inr ⟨show a j+weight w s=t.filtration by omega,
    .inr ⟨ht.symm,.inl (show s.card<t.factors by omega)⟩⟩

theorem ordered_family (e : MatchRows D x L f a J Y b)
    (hs : range 55 ⊆ S) (hw : ∀ i < 55, w i = directPlan.degree i)
    (hy : ∀ j ∈ J, Ladder K H (Y j) w S) :
    Ordered (J:=J) (S:=S) D H x L f K a w (family K Y b) := by
  refine ⟨matched K e hs hw,?_,?_⟩
  · intro i hi k hk n r hr t ht
    obtain ⟨hj,ha,hb,_⟩ := e.early i hi k hk
    rw [← hb]
    rw [← ha] at ht
    exact earlier_slot (X:=fun j => operations K V (Y j)) (b:=b) hj n ht
      (move_earlier _ ((hy _ hj).span n r hr))
  · intro i hi k hk r hr t hd ht hl
    obtain ⟨hj,ha,hb,he⟩ := e.early i hi k hk
    rw [smallRow,← hb]
    rw [← ha] at hd
    apply earlier_short hj (size r) (r.length+1) hd ht hl
    refine (hy _ hj).length_bound ?_ r (fun l hl => (hr l hl).2) _
    intro j hj
    refine ⟨hs (mem_range.mpr (by omega)),?_,?_⟩
    · rw [hw _ (by omega),Plan.degree,ite_eq_left hj]
    rw [he j (by omega),factor,ite_eq_left hj,atom_single,lie]

variable {G : ℕ → Submodule K V}

theorem transfers (p : Chart D H x u L f) (hy : ∀ j ∈ J, Ladder K H (Y j) w S) :
    Transfers (fun j => operations K V (Y j)) w J S b := by
  intro j hj i hi c
  let k := c.1.val
  have h := hy k c.1.property
  have hm := h.word p.image.mul p.image.unit (order c.2.val)
    (order_allowed _ (mem_powerset.mp c.2.property))
  rw [order_weight] at hm
  have he := p.image.mul ((hy j hj).member _ hi) hm
  rw [add_comm] at he
  have hs := move_earlier (b k) (h.span _ _ he)
  rw [mul_smul] at hs
  change Y j i • family K Y b c ∈ _
  rw [on_column]
  exact hs

def cascade (p : Chart D H x u L f) (hy : ∀ j ∈ J, Ladder K H (Y j) w S)
    (hg : ∀ n r, r ∈ H n → ∀ m z, z ∈ G m → r • z ∈ G (m+n)) :
    Cascade (J:=J) (S:=S) a w G (family K Y b) :=
  axes (fun j hj => (hy _ hj).restricted V) (transfers p hy)
    (fun j hj i hi n z hz => hg _ _ ((hy _ hj).member _ hi) _ z hz)

theorem before (p : Chart D H x u L f) (hy : ∀ j ∈ J, Ladder K H (Y j) w S)
    (hg : ∀ n r, r ∈ H n → ∀ m z, z ∈ G m → r • z ∈ G (m+n))
    (hb : ∀ j ∈ J, b j ∈ G (a j)) (c : Col J S) : family K Y b c ∈ G (Bill.shift a w c) := by
  rw [on_column,Bill.shift,← order_weight]
  exact hg _ _ ((hy _ c.1.property).word p.image.mul p.image.unit _
    (order_allowed _ (mem_powerset.mp c.2.property))) _ _ (hb _ c.1.property)

end

end UnitDistance.BinaryTower.DirectGrowth
