module

public import UnitDistance.BinaryTower.DirectWide

@[expose] public section

/-! Induction on the original recurrence, including the degree-eight
queries. The dictionary can be partial, and is eliminated from the result. -/
namespace UnitDistance.BinaryTower.DirectCode.Wide
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open Trace (Poly Block)
open Trace.Raw

def AgreesBelow (T : Tree) (P : Oracle) (d : ℕ) : Prop :=
  ∀ a b n w, rank a b < d → T.get a b n = some w → EqualModTwo w (P a b n)

theorem term_sound {T : Tree} {P : Oracle} {a b n f : ℕ}
    (ih : AgreesBelow T P (rank a b)) (hf : 0 < f) (p : Split) (hp : p ∈ splits b n)
    (v : Poly) (h : term T.get f b n p = some v) :
    EqualModTwo v (contribution P f b n p) := by
  by_cases hx : p.1 < f ∨ p.1 = b
  · simp [term,hx] at h
    subst v
    simp only [contribution,ite_eq_left hx]
    exact .refl _
  obtain ⟨hw,_,_,_⟩ := ((splits_spec b n).2 p).mp hp
  have h₁ : rank f p.1 < rank a b := by unfold rank; split_ifs <;> omega
  have h₂ : rank 0 (b-p.1) < rank a b := by unfold rank; split_ifs <;> omega
  rw [contribution,ite_eq_right hx]
  cases hu : T.get f p.1 (n-p.2.2) with
  | none => simp [term,hx,hu] at h
  | some x =>
    have hleft := ih _ _ _ _ h₁ hu
    cases x with
    | nil =>
      simp [term,hx,hu] at h
      subst v
      exact hleft.product (.refl _) n
    | cons c cs =>
      cases ht : T.get 0 (b-p.1) (n-p.2.1) with
      | none => simp [term,hx,hu,ht] at h
      | some y =>
        simp [term,hx,hu,ht] at h
        subst v
        exact hleft.product (ih _ _ _ _ h₂ ht) n

theorem step_sound {T : Tree} {P : Oracle} {a b n : ℕ} {q : Poly}
    (ih : AgreesBelow T P (rank a b)) (hb : base a b n = none)
    (h : step T.get a b n = some q) : EqualModTwo q (expand P a b n) := by
  have hz : b ≠ 0 := by rintro rfl; simp [base] at hb
  let f := if a = 0 then low b else a
  have hf : 0 < f := by unfold f; split; exact low_pos hz; omega
  cases hw : (splits b n).mapM (term T.get f b n) with
  | none =>
    unfold f at hw
    by_cases hu : a &&& b = 0
    · simp [step,hu,hw] at h
    · cases hv : T.get 0 b n <;> simp [step,hu,hw,hv] at h
  | some w =>
    have hs := EqualModTwo.mapped _ _ _ (term_sound ih hf) hw
    unfold expand
    unfold f at hw hs
    by_cases hu : a &&& b = 0
    · simp [step,hu,hw] at h
      subst q
      simpa only [ite_eq_left hu,List.nil_append] using hs
    · have ha : a ≠ 0 := by rintro rfl; simp at hu
      cases hv : T.get 0 b n with
      | none => simp [step,hu,hw,hv] at h
      | some v =>
        simp [step,hu,hw,hv] at h
        subst q
        rw [ite_eq_right hu]
        exact (ih 0 b n v (by simp [rank,ha]) hv).append hs

theorem Correct.agrees {T : Tree} (h : Correct T) (d : ℕ) :
    AgreesBelow T (raw d) d := by
  induction d with
  | zero => intro a b n w hlt; omega
  | succ d ih =>
    intro a b n w hlt hg
    rw [raw]
    dsimp only
    rcases h.equation hg with hb | ⟨hb,q,hq,he⟩
    · rw [hb]
      exact .refl _
    · rw [hb]
      exact he.symm.trans (step_sound (fun x y z r hxy => ih x y z r (by omega)) hb hq)

end UnitDistance.BinaryTower.DirectCode.Wide
