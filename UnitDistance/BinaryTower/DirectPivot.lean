module

public import UnitDistance.BinaryTower.DirectPivotOrder

@[expose] public section

/-! Construct the delayed columns from the actual derivative, the
Frobenius shift and ordered spanning properties. A positive suffix,
a higher filtration step and a smaller slot are treated separately. -/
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

variable {q : Identity} {c : Certificate} {k : ℕ}
namespace Ordered
variable (o : Ordered D H x L f K a w v) (p : Chart D H x u L f)

theorem summands (T : Submodule K V) {I : Type} (l : List I) (b : I → R) (y : V)
    (h : ∀ i ∈ l, b i • y ∈ T) : (l.map b).sum • y ∈ T := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,add_smul]
    exact T.add_mem (h a (by simp)) (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)))

include o p

theorem side (hc : q.check rules = true) (h : Symbols.valid c q f = true) (b : ℕ) :
    (q.rest.map (other D x u b L f)).sum ∈ earlierSpan (K:=K) a w v (target f k q) := by
  apply list_sum_mem
  intro z hz
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
  rw [other]
  split
  next hr =>
    have hs := (parts h).1
    simp only [Identity.supports,Bool.and_eq_true,List.all_eq_true] at hs
    simp only [Identity.check,Bool.and_eq_true,List.all_eq_true] at hc
    have ht := hc.1.2 j hj
    simp only [Identity.acceptable,Bool.and_eq_true,decide_eq_true_eq] at ht
    have hf := p.dyad
    have hn := Nat.mod_lt (loc b L (row j) (DirectCode.shift j)) (show 0 < f by omega)
    apply o.depth _ (hs.2 _ hj) _ hn _ _ (p.coeff b j)
    rcases ht.2 with hh|hh|⟨he,hl⟩
    · omega
    · exact .inl hh
    exact .inr ⟨he,earlier_column hf (hs.2 _ hj) hs.1 hl hn⟩
  exact Submodule.zero_mem _

theorem main [CharP R 2] (hc : q.check rules = true) (h : Symbols.valid c q f = true)
    (hk : k < f) :
    primary D x u (origin L f q.tag k) q • baseRow D x L q.tag k -
      actionRow D x L f q.tag k (factors (highest q)) ∈
        earlierSpan (K:=K) a w v (target f k q) := by
  let E := earlierSpan (K:=K) a w v (target f k q)
  let z := localBasis D x L f q.tag k
  let y := baseRow D x L q.tag k
  have hh := o.depth _ (main_available h) _ hk _ _ (p.leading_term hc h k)
    (target f k q) (.inl (by change q.start < _; omega))
  have ht : (c.tied.map (fun m => ((factors m).map (atomLie z)).prod)).sum • y ∈ E :=
    summands _ _ _ _ (o.tied h hk)
  have hs : (c.small.map (fun r => (r.map (lie z)).prod)).sum • y ∈ E :=
    summands _ _ _ _ (o.shorter h hk)
  have hsum := E.add_mem hh (E.add_mem ht hs)
  rw [sub_smul,terms,add_smul,add_smul,add_assoc _ _ (_ • _),← sub_sub,sub_add_cancel] at hsum
  exact hsum

theorem raised [CharP A 2] [CharP R 2] (G : ℕ → Submodule K V) (hg : Antitone G)
    (he : ∀ n, F n ≤ (G (n+1)).toAddSubgroup) (hc : q.check rules = true)
    (h : Symbols.valid c q f = true) (hk : k < f) {r : ℕ} (hr : q.start+r ≤ q.limit+1) :
    ∃ z : Col J S, z.1.val = slot f q.tag k ∧ z.2.val = (highest q).toFinset ∧
      Raised a w G v z r := by
  obtain ⟨z,hz,hm,ht,hv⟩ := o.top h hk
  refine ⟨z,hz,hm,?_⟩
  have hy : Bill.shift a w z = q.start := congrArg Key.filtration ht
  rw [Raised,ht,hy]
  let E := earlierSpan (K:=K) a w v (target f k q)
  have hh := hg hr (he _ (p.row_sum hc (parts h).1 k))
  have hl := o.main p hc h hk
  rw [← hv] at hl
  have hs := E.add_mem hl (o.side p (k:=k) hc h (origin L f q.tag k))
  rw [sub_add_eq_add_sub] at hs
  apply Submodule.mem_sup.mpr
  refine ⟨_,hh,_,E.neg_mem hs,?_⟩
  change _ + -(_ + _ - v z) = _
  rw [baseRow,← sub_eq_add_neg,sub_sub_cancel]

end Ordered
end

end UnitDistance.BinaryTower.DirectGrowth
