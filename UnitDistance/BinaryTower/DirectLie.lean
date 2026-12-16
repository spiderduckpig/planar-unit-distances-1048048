module

public import UnitDistance.BinaryTower.DirectLinear
public import UnitDistance.BinaryTower.DirectAll

@[expose] public section

/-! A bracket of any length contributes at most one factor to the
leading product. All terms of larger weight may have arbitrary length. -/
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
open DirectCode.Symbols

namespace Ladder
variable (h : Ladder K H y w S)
include h

theorem one_more {r : R} {i : ℕ} (hi : i ∈ S)
    (hr : r ∈ lower (operations K R y) w S 1 d 2) :
    y i*r-r*y i ∈ lower (operations K R y) w S 1 (w i+d) 2 := by
  induction hr using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb =>
    rw [mul_add,add_mul,add_sub_add_comm]
    exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    rw [mul_smul_comm,smul_mul_assoc,← smul_sub]
    exact Submodule.smul_mem _ _ ha
  | mem r hr =>
    obtain ⟨l,⟨hl,hd⟩,rfl⟩ := hr
    rw [op_one]
    rcases hd with hh|⟨he,hn⟩
    · apply Submodule.sub_mem
      · apply Submodule.subset_span
        refine ⟨i::l,⟨?_,.inl (by rw [wt_cons];omega)⟩,?_⟩
        · intro j hj
          rcases List.mem_cons.mp hj with rfl|hj
          · exact hi
          exact hl j hj
        rw [op_one,mon,List.map_cons,List.prod_cons]
        rfl
      · apply Submodule.subset_span
        refine ⟨l++[i],⟨?_,.inl ?_⟩,?_⟩
        · intro j hj
          rcases List.mem_append.mp hj with hj|hj
          · exact hl j hj
          rw [List.mem_singleton.mp hj]; exact hi
        · rw [show wt w (l++[i])=wt w l+w i by simp [wt]]
          omega
        simp [op_one,mon]
    match l with
    | [] => simp [mon]
    | [j] =>
      have hw : d=w j := by simpa [wt] using he
      rw [hw,show mon y [j]=y j by simp [mon]]
      exact h.comm _ hi _ (hl j (by simp))
    | _::_::_ => simp at hn

theorem lie_order {z : ℕ → R} (hz : ∀ j < 7, j ∈ S ∧ w j=1 ∧ y j=z j)
    (l : Word) (hl : ∀ j ∈ l, j < 7) :
    lie z l ∈ lower (operations K R y) w S 1 l.length 2 := by
  match l with
  | [] => rw [lie]; exact Submodule.zero_mem _
  | [i] =>
    obtain ⟨hi,hw,he⟩ := hz i (hl _ (by simp))
    apply Submodule.subset_span
    refine ⟨[i],⟨by simpa [allowed] using hi,.inr ⟨by simp [wt,hw],by simp⟩⟩,?_⟩
    simp [op_one,mon,lie,he]
  | i::j::l =>
    obtain ⟨hi,hw,he⟩ := hz i (hl _ (by simp))
    have hm := h.one_more hi (lie_order hz (j::l)
      (fun k hk => hl _ (List.mem_cons_of_mem _ hk)))
    rw [hw,he,Nat.add_comm] at hm
    rw [lie,List.length_cons]
    exact hm

theorem length_bound {z : ℕ → R} (hz : ∀ j < 7, j ∈ S ∧ w j=1 ∧ y j=z j)
    (r : Factors) (hr : ∀ l ∈ r, ∀ j ∈ l, j < 7) (b : V) :
    (r.map (lie z)).prod • b ∈ earlier (operations K V y) w S b (size r) (r.length+1) := by
  apply (h.restricted V).lower_le
  induction r with
  | nil =>
    apply Submodule.subset_span
    exact ⟨[],⟨by simp [allowed],.inr ⟨rfl,by decide⟩⟩,by simp [run]⟩
  | cons l r ih =>
    have he : ∀ z', byLeft K R V (lie z l) z' ∈
        lower (operations K V y) w S z' l.length 2 :=
      fun z' => move_lower z' (h.lie_order hz l (hr _ (by simp)))
    rw [List.map_cons,List.prod_cons,mul_smul,List.length_cons,
      show size (l::r)=l.length+size r by simp [size]]
    exact lower_act he (ih (fun w hw => hr _ (List.mem_cons_of_mem _ hw)))

end Ladder
end

end UnitDistance.BinaryTower.DirectGrowth
