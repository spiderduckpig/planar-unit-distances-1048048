module

public import UnitDistance.BinaryTower.DirectJetLaw
public import UnitDistance.BinaryTower.DirectFrame
public import UnitDistance.BinaryTower.DirectQuartic

@[expose] public section

/-! Read first coordinates and ordered products in a local quotient.
A monotone pair of indices cannot be the transposed pair of any
other listed bracket. Cubic and quartic readings separate the two higher degrees. -/
namespace UnitDistance.BinaryTower.DirectGrowth
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open GroupAugmentation DirectCode DirectCode.Symbols BasisChange
open scoped Classical
noncomputable section
namespace Jet

variable {K G : Type} [Field K] [Group G]

def lo (i : ℕ) : ℕ := ((factor i)[0]?).getD 0
def hi (i : ℕ) : ℕ := ((factor i)[1]?).getD 0

theorem pairs : ∀ i : Fin 28, 7 ≤ i.val →
    lo i.val < hi i.val ∧ hi i.val < 7 ∧ factor i.val = [lo i.val,hi i.val] := by
  decide +kernel

theorem factors_distinct : ∀ i j : Fin 28, factor i.val = factor j.val → i = j := by
  decide +kernel

theorem one_lt (i : ↥(block 1)) : i.val < 7 := by
  obtain ⟨h,e⟩ := Finset.mem_filter.mp i.property
  have := Finset.mem_range.mp h
  simp only [Plan.degree,show directPlan.boundary = 28 by rfl,
    show directPlan.quarticStart = 41 by rfl] at e
  split_ifs at e <;> omega

theorem pair_lt (i : ↥(block 2)) : i.val < 28 := by
  have h := (Finset.mem_filter.mp i.property).2
  simp only [Plan.degree,show directPlan.boundary = 28 by rfl,
    show directPlan.quarticStart = 41 by rfl] at h
  split_ifs at h <;> omega

theorem pair_info (i : ↥(block 2)) :
    lo i.val < hi i.val ∧ hi i.val < 7 ∧ factor i.val = [lo i.val,hi i.val] := by
  have e := (Finset.mem_filter.mp i.property).2
  apply pairs ⟨i.val,pair_lt i⟩
  change 7 ≤ i.val
  simp only [Plan.degree] at e
  split_ifs at e <;> omega

theorem ident (i j : ↥(block 2)) (ha : lo i.val = lo j.val) (hb : hi i.val = hi j.val) :
    i = j := by
  have hi := pair_lt i
  have hj := pair_lt j
  apply Subtype.ext
  exact congrArg Fin.val (factors_distinct ⟨i.val,hi⟩ ⟨j.val,hj⟩ (by
    change factor i.val = factor j.val
    rw [(pair_info i).2.2,(pair_info j).2.2,ha,hb]))

variable {x : ℕ → A K G} {f : ℕ}

theorem Data.independent (h : Data x f) (hx : ∀ j, x j ∈ power K G 1)
    (σ : ℕ → ℕ) (hs : ∀ i < 7, ∀ j < 7, σ i % f = σ j % f → i = j)
    (hcub : LinearIndependent K (project (frame (x ∘ σ)) 3))
    (hquart : LinearIndependent K (project (frame (x ∘ σ)) 4)) :
    BasisChange.Independent (x ∘ σ) := by
  refine ⟨?_,?_,hcub,hquart⟩
  · apply dual (y:=fun i : ↥(block 1) => frame (x ∘ σ) i.val) (n:=1)
    intro i
    refine ⟨_, first (h.add (σ i.val)),fun j => ?_⟩
    have he : σ i.val % f = σ j.val % f ↔ i = j :=
      ⟨fun h => Subtype.ext (hs _ (one_lt i) _ (one_lt j) h),by rintro rfl; rfl⟩
    rw [frame,factor,ite_eq_left (one_lt j),atom_single,lie,Function.comp_apply,h.tangent]
    simp only [he]
    split_ifs <;> rfl
  · apply dual (y:=fun i : ↥(block 2) => frame (x ∘ σ) i.val) (n:=2)
    intro i
    obtain ⟨ha,hb,hef⟩ := pair_info i
    have ht : σ (lo i.val) % f ≠ σ (hi i.val) % f :=
      fun e => ha.ne (hs _ (ha.trans hb) _ hb e)
    obtain ⟨l,hl,he⟩ := h.pair hx _ _ ht
    refine ⟨l,hl,fun j => ?_⟩
    obtain ⟨hc,hd,hjf⟩ := pair_info j
    rw [frame,hjf,atom_pair,lie,lie,Function.comp_apply,Function.comp_apply,map_sub,he,he]
    have hdirect : σ (lo i.val) % f = σ (lo j.val) % f ∧
        σ (hi i.val) % f = σ (hi j.val) % f ↔ i = j := by
      constructor
      · intro e
        exact ident i j (hs _ (ha.trans hb) _ (hc.trans hd) e.1) (hs _ hb _ hd e.2)
      · rintro rfl; exact ⟨rfl,rfl⟩
    have hrev : ¬ (σ (lo i.val) % f = σ (hi j.val) % f ∧
        σ (hi i.val) % f = σ (lo j.val) % f) := by
      intro e
      have := hs _ (ha.trans hb) _ hd e.1
      have := hs _ hb _ (hc.trans hd) e.2
      omega
    have key (P Q : Prop) [Decidable P] [Decidable Q] :
        (if P then (1:K) else 0) * (if Q then 1 else 0) = if P ∧ Q then 1 else 0 := by
      by_cases hp : P <;> simp [hp]
    rw [key,key,ite_eq_right hrev,sub_zero]
    simp only [hdirect]
    split_ifs <;> rfl

theorem rotate {n f : ℕ} (hn : 7 ≤ n) (hf : 7 ≤ f) :
    ∀ i < 7, ∀ j < 7, (n-i%f)%f = (n-j%f)%f → i = j := by
  intro i hi j hj e
  rw [Nat.mod_eq_of_lt (show i < f by omega),Nat.mod_eq_of_lt (show j < f by omega)] at e
  have hh : n-i ≡ n-j [MOD f] := e
  have he : n-i+i ≡ n-j+j [MOD f] := by rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)]
  have hr : i%f = j%f := hh.add_left_cancel he
  rwa [Nat.mod_eq_of_lt (show i < f by omega),Nat.mod_eq_of_lt (show j < f by omega)] at hr

def mark (i : ↥(block 3)) : Fin 13 :=
  ⟨i.val-28, by
    have h := (Finset.mem_filter.mp i.property).2
    simp only [Plan.degree,show directPlan.boundary = 28 by rfl,
      show directPlan.quarticStart = 41 by rfl] at h
    split_ifs at h <;> omega⟩

theorem mark_val (i : ↥(block 3)) : 28 + (mark i).val = i.val := by
  have h := (Finset.mem_filter.mp i.property).2
  simp only [Plan.degree,show directPlan.boundary = 28 by rfl,
    show directPlan.quarticStart = 41 by rfl] at h
  dsimp [mark]
  split_ifs at h <;> omega

theorem third_independent {n : ℕ} (h : Three x f) (hf : f = 8 ∨ f = 10) (hn : f ≤ n) :
    LinearIndependent K (project (frame (fun j => x (n-j%f))) 3) := by
  apply dual (y:=fun i : ↥(block 3) => frame (fun j => x (n-j%f)) i.val) (n:=3)
  intro i
  obtain ⟨l,hl,he⟩ := Cubic.read h hf hn (mark i)
  refine ⟨l,hl,fun j => ?_⟩
  have hmark : mark i = mark j ↔ i = j := by
    refine ⟨fun eq => Subtype.ext ?_, by rintro rfl; rfl⟩
    rw [← mark_val i,← mark_val j,eq]
  have hv := he (mark j)
  have hw : atomLie (fun u => x (n-u%f)) (factor (28+(mark j).val)) =
      lie (fun u => x (n-u%f)) (factor (28+(mark j).val)) := by
    rw [Cubic.shape,atom_triple]
  rw [← hw,mark_val] at hv
  simp only [hmark] at hv
  unfold frame
  split_ifs at hv ⊢ <;> exact hv

def fourthIndex (i : ↥(block 4)) : Fin 14 :=
  ⟨i.val-41, by have := Finset.mem_range.mp (Finset.mem_filter.mp i.property).1; omega⟩

theorem fourthIndex_val (i : ↥(block 4)) : 41 + (fourthIndex i).val = i.val := by
  have h := (Finset.mem_filter.mp i.property).2
  simp only [Plan.degree,show directPlan.boundary = 28 by rfl,
    show directPlan.quarticStart = 41 by rfl] at h
  dsimp [fourthIndex]
  split_ifs at h <;> omega

theorem fourth_independent {n : ℕ} (h : Four x f) (hf : f = 8 ∨ f = 10) (hn : f ≤ n) :
    LinearIndependent K (project (frame (fun j => x (n-j%f))) 4) := by
  apply dual (y:=fun i : ↥(block 4) => frame (fun j => x (n-j%f)) i.val) (n:=4)
  intro i
  obtain ⟨l,hl,he⟩ := Quartic.read h hf hn (fourthIndex i)
  refine ⟨l,hl,fun j => ?_⟩
  have hfourthIndex : fourthIndex i = fourthIndex j ↔ i = j := by
    refine ⟨fun eq => Subtype.ext ?_, by rintro rfl; rfl⟩
    rw [← fourthIndex_val i,← fourthIndex_val j,eq]
  have hv := he (fourthIndex j)
  rw [fourthIndex_val] at hv
  simp only [hfourthIndex] at hv
  unfold frame
  split_ifs at hv ⊢ <;> exact hv

theorem Data.seven (h : Data x f) (hx : ∀ j, x j ∈ power K G 1)
    (ht : Three x f) (hq : Four x f) (hf : f = 8 ∨ f = 10) {L : ℕ} (hL : 10 ≤ L) (i l : ℕ) :
    BasisChange.Independent (DirectCode.Symbols.seven x (origin L f i l) f i) := by
  let n := origin L f i l + 7 - chartStart i
  have hn : f ≤ n := by
    have hs : chartStart i ≤ 16 := min_le_left _ _
    dsimp [n,origin]
    omega
  exact h.independent hx (fun j => n-j%f) (rotate (by omega : 7 ≤ n) (by omega))
    (third_independent ht hf hn) (fourth_independent hq hf hn)

end Jet
end

end UnitDistance.BinaryTower.DirectGrowth
