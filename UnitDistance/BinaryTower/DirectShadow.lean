module

public import UnitDistance.BinaryTower.DirectExtendRows

@[expose] public section

/-! Bounding the product of the ordered weights by the binary Hilbert
sum needs only spanning and a bound on the number of directions. Lift
dual coordinates to control the ranks before extending scalars. -/
namespace UnitDistance.BinaryTower.DirectGrowth
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open GroupAugmentation
open TenGrowth (k)
noncomputable section
namespace ExtendField

variable {K G : Type} [Field K] [Group G] [Algebra k K]
open Module Bill Bill.PBW Finset

variable [Fintype G] {S : Finset ℕ} {w : ℕ → ℕ}

theorem power_rank (K : Type) [Field K] [Algebra k K] (n : ℕ) :
    finrank k (power k G n) ≤ finrank K (power K G n) := by
  let T := power k G n
  let d := finrank k T
  let b := Module.finBasis k T
  let x := fun i : Fin d => includeK K G (T.subtype (b i))
  choose l hl using (fun i : Fin d => LinearMap.exists_extend (b.coord i))
  have he (i r : Fin d) : extend K (l i) (x r) = if i = r then 1 else 0 := by
    rw [show x r = includeK K G (T.subtype (b r)) by rfl,extend_apply,
      ← LinearMap.comp_apply,hl,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]
    simp [eq_comm]
  have hi : LinearIndependent K x := by
    rw [linearIndependent_iff']
    intro s a hm i hi
    have hh := congrArg (extend K (l i)) hm
    rw [map_sum,map_zero,sum_eq_single_of_mem i hi] at hh
    · simpa [he] using hh
    intro r _ hr
    simp [he,Ne.symm hr]
  have hs : Submodule.span K (Set.range x) ≤ power K G n := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact lift_mem (b i).property
  have hh := Submodule.finrank_mono hs
  rw [finrank_span_eq_card hi,Fintype.card_fin] at hh
  exact hh

def late (w : ℕ → ℕ) (S : Finset ℕ) (n : ℕ) :=
  S.powerset.filter fun u => n ≤ weight w u

def early (w : ℕ → ℕ) (S : Finset ℕ) (n : ℕ) :=
  S.powerset.filter fun u => weight w u + 1 ≤ n

theorem span_count {y : ℕ → A K G}
    (h : Ladder K (fun n => (power K G n).toAddSubgroup) y w S) (n : ℕ) :
    finrank k (power k G n) ≤ (late w S n).card := by
  let z := fun u : ↥(late w S n) => mon y (order u.val)
  have hs : power K G n ≤ Submodule.span K (Set.range z) := by
    intro x hx
    apply (show earlier (operations K (A K G) y) w S 1 n (S.card+1) ≤ _ from ?_)
      (h.span n x hx)
    apply Submodule.span_le.mpr
    rintro _ ⟨s,⟨hs,he⟩,rfl⟩
    apply Submodule.subset_span
    have ht : s ∈ late w S n := mem_filter.mpr ⟨mem_powerset.mpr hs,by omega⟩
    exact ⟨⟨s,ht⟩,(op_one K y (order s)).symm⟩
  have hm := (power_rank (G:=G) K n).trans
    ((Submodule.finrank_mono hs).trans (finrank_range_le_card z))
  rwa [Fintype.card_coe] at hm

theorem counts (w : ℕ → ℕ) (S : Finset ℕ) (n : ℕ) :
    (early w S n).card + (late w S n).card = 2^S.card := by
  rw [← Finset.card_powerset]
  have hh := Finset.card_filter_add_card_filter_not
    (s:=S.powerset) (fun u => weight w u+1 ≤ n)
  simpa only [early,late,not_le,Nat.lt_succ_iff] using hh

open SixGrowth (seen seen_rank)
theorem shadow {y : ℕ → A K G}
    (h : Ladder K (fun n => (power K G n).toAddSubgroup) y w S)
    (hc : 2^S.card ≤ Nat.card G) (n : ℕ) :
    ((early w S n).card:ℝ) ≤ seen (power k G) ⊤ n := by
  have hr := seen_rank (power k G) ⊤ n
  rw [top_inf_eq,finrank_top,Module.finrank_eq_card_basis (MonoidAlgebra.basis G k)] at hr
  rw [Nat.card_eq_fintype_card] at hc
  have hn : (early w S n).card + finrank k (power k G n) ≤ Fintype.card G :=
    (Nat.add_le_add_left (span_count h n) _).trans ((counts _ _ _).le.trans hc)
  have hu := Nat.cast_le (α:=ℝ) |>.mpr hn
  rw [Nat.cast_add] at hu
  linarith only [hu,hr]

end ExtendField
end

end UnitDistance.BinaryTower.DirectGrowth
