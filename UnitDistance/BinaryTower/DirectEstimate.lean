module

public import UnitDistance.BinaryTower.DirectSlots

@[expose] public section

/-! An end-to-end bound for the cost of the binary row subspace.
Inputs are the twisted filtered algebra, the Taylor equations, ordered
algebra bases and the ordinary spanning condition after scalar extension.
There is no hypothesis on the cost, delay, rank or price of the rows. -/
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

open SixGrowth (k)
open Filtered

def rowSpace (K : Type) [Field K] [Module K V] (H : ℕ → AddSubgroup R)
    (b : ℕ → V) (J : Finset ℕ) :=
  Submodule.span K {z | ∃ i ∈ J, ∃ r ∈ H 0, z = r • b i}

theorem space_le (hy : ∀ j ∈ J, Ladder K H (Y j) w S) :
    rowSpace K H b J ≤ Submodule.span K (Set.range (family (J:=J) (S:=S) K Y b)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,r,hr,rfl⟩
  have hs := move_earlier (b i) ((hy _ hi).span _ _ hr)
  apply (show earlier (operations K V (Y i)) w S (b i) 0 (S.card+1) ≤ _ from ?_) hs
  apply Submodule.span_le.mpr
  rintro _ ⟨s,⟨ht,_⟩,rfl⟩
  apply Submodule.subset_span
  exact ⟨(⟨i,hi⟩,⟨s,mem_powerset.mpr ht⟩),rfl⟩

structure Test (C : Cut) (f : ℕ) (P : List Row) (t : ℚ) : Prop where
  full : complete C f = true
  legal : compatible f C P = true
  leaders : Symbols.Realized f P
  cap : amount f C (P.map changeRow) ≤ t

variable [CharP A 2] [CharP R 2]
    {X : Type} [AddCommGroup X] [Module k X] [Module.Finite k X] [Module.Finite K V]
    {G : ℕ → Submodule K V} {T : ℕ → Submodule k X} {U : Submodule k X}
    {j : X → V} {σ : k →+* K} {C : Cut} {P : List Row} {t : ℚ}

theorem Test.bound (test : Test C f P t) (p : Chart D H x u L f)
    (e : MatchRows D x L f a J Y b)
    (hs : range 55 ⊆ S) (hw : ∀ i < 55, w i = directPlan.degree i)
    (hy : ∀ j ∈ J, Ladder K H (Y j) w S)
    (hg : Antitone G) (he : ∀ n, F n ≤ (G (n+1)).toAddSubgroup)
    (hm : ∀ n r, r ∈ H n → ∀ m z, z ∈ G m → r • z ∈ G (m+n))
    (hb : ∀ j ∈ J, b j ∈ G (a j))
    (ι : ℕ → Fin f × ℕ) (hi : Set.InjOn ι J) (ha : ∀ i ∈ J, C.Accept (ι i).2 (a i))
    (ht : Antitone T) (hr : Extends T G j σ) (hu : ∀ r ∈ U, j r ∈ rowSpace K H b J)
    (M : ℕ) : SixGrowth.cost directPlan T U M ≤ (t:ℝ) * (total directPlan w S:ℝ) := by
  have hn := slot_charge C directPlan f ι hi ha
  have hp := (ordered_family e hs hw hy).estimate p (cascade p hy hm) hg he
    test.leaders test.legal (all_early test.full e) hs hw (before p hy hm hb) hn test.cap
  have hh := reflect_cost (P:=directPlan) ht hr
    (fun r h => space_le hy (hu r h)) hp M
  rwa [Rat.cast_mul] at hh

end

end UnitDistance.BinaryTower.DirectGrowth
