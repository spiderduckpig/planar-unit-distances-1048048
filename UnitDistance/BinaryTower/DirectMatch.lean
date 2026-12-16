module

public import UnitDistance.BinaryTower.DirectLie

@[expose] public section

/-! Match a filtered ring basis at a coordinate to its seven tangent
letters and twenty-one brackets and thirteen cubic and fourteen quartic lifts. Only the first 55 entries and the weight
of the coordinate are prescribed. -/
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

structure MatchRows (D : Fox W F R) (x : ℕ → A) (L f : ℕ) (a : ℕ → ℕ)
    (J : Finset ℕ) (Y : ℕ → ℕ → R) (b : ℕ → V) : Prop where
  early : ∀ i, available f i = true → ∀ k < f,
    slot f i k ∈ J ∧ a (slot f i k) = DirectCode.degree i ∧
    b (slot f i k) = baseRow D x L i k ∧
    ∀ j < 55, Y (slot f i k) j = atomLie (localBasis D x L f i k) (factor j)

def family (K : Type) [Field K] [Module K V] [SMulCommClass R K V]
    (Y : ℕ → ℕ → R) (b : ℕ → V) (c : Col J S) :=
  vectors (fun j => operations K V (Y j)) b c

omit [Algebra K R] [IsScalarTower K R V] in
theorem on_column (c : Col J S) : family K Y b c =
    mon (Y c.1) (order c.2.val) • b c.1 :=
  op_run _ _ _ _

theorem order_mask {m : Word} (h : ordered m = true) :
    m.Nodup ∧ order m.toFinset = m ∧ ∀ i ∈ m, i < 55 := by
  simp only [ordered,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  have hn : m.Nodup := h.1.imp (fun ht => ne_of_gt ht)
  exact ⟨hn,(List.toFinset_sort _ hn).mpr (h.1.imp (fun ht => le_of_lt ht)),h.2⟩

theorem factor_degree (i : ℕ) (hi : i < 55) :
    (factor i).length = directPlan.degree i := by
  interval_cases i <;> decide +kernel

theorem mask_degree (hw : ∀ i < 55, w i = directPlan.degree i) {m : Word}
    (h : ordered m = true) : weight w m.toFinset = size (factors m) := by
  obtain ⟨hn,_,hr⟩ := order_mask h
  rw [weight,List.sum_toFinset _ hn,size,factors,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  exact (hw i (hr i hi)).trans (factor_degree i (hr _ hi)).symm

theorem matched (K : Type) [Field K] [Module K V] [SMulCommClass R K V]
    (e : MatchRows D x L f a J Y b) (hs : range 55 ⊆ S)
    (hw : ∀ i < 55, w i = directPlan.degree i)
    (i : ℕ) (hi : available f i = true) (k : ℕ) (hk : k < f) (m : Word)
    (hm : ordered m = true) :
    ∃ z : Col J S, z.1.val = slot f i k ∧ z.2.val = m.toFinset ∧
      orderKey a w z = rankKey f i k m ∧ family K Y b z = actionRow D x L f i k (factors m) := by
  obtain ⟨hj,ha,hb,he⟩ := e.early i hi k hk
  obtain ⟨hn,ho,hr⟩ := order_mask hm
  have ht : m.toFinset ⊆ S :=
    fun i h => hs (mem_range.mpr (hr i (List.mem_toFinset.mp h)))
  let z : Col J S := (⟨slot f i k,hj⟩,⟨m.toFinset,mem_powerset.mpr ht⟩)
  refine ⟨z,rfl,rfl,?_,?_⟩
  · simp only [orderKey,Bill.shift,z,ha,mask_degree hw hm,rankKey,
      List.toFinset_card_of_nodup hn,List.sum_toFinset _ hn,key]
    rw [add_comm]
  · rw [on_column]
    change mon (Y (slot f i k)) (order m.toFinset) • b (slot f i k) = _
    rw [ho,hb,actionRow,mon,factors,List.map_map]
    apply congrArg (fun t : R => t • baseRow D x L i k)
    apply congrArg List.prod
    exact List.map_congr_left (fun j hj => he _ (hr _ hj))

end

end UnitDistance.BinaryTower.DirectGrowth
