module

public import UnitDistance.BinaryTower.DirectRotation

@[expose] public section

/-! Frobenius translates of an actual equation have the same row up
to left multiplication by a power of the Frobenius unit. This uses the
full twisted equation, including the right factor in the free algebra. -/
namespace UnitDistance.BinaryTower.DirectCode
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open Slope Slope.Weights Trace.Raw
open Wide (datum)
noncomputable section

variable {A : Type} [Ring A] {x y : ℕ → A} {u : A} {f L B : ℕ}

theorem intertwines (hu : ∀ i, u*x i=y i*u) (b : ℕ) :
    u * pc x b = pc y b * u ∧ ∀ a, u * qc x a b = qc y a b * u := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases hb : b = 0
    · simp [hb,pc_zero,qc_zero]
    have hp := Nat.pos_of_ne_zero hb
    have hw (a : ℕ) : u * resto x a b = resto y a b * u := by
      rw [resto,resto,Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hi0 : i = 0
      · simp [hi0,qc_zero]
      rw [← mul_assoc,(ih i (Finset.mem_range.mp hi)).2 a,mul_assoc,
        (ih (b-i) (by omega)).1,← mul_assoc]
    have he : u * pc x b = pc y b * u := by
      rw [pc_pos x hp,pc_pos y hp]
      split
      · exact hu _
      exact hw _
    refine ⟨he,fun a => ?_⟩
    rw [qc_pos x _ hp,qc_pos y _ hp,mul_add,add_mul,hw]
    split
    · rw [he]
    simp

def equation (x : ℕ → A) (L i k : ℕ) :=
  atScale (shiftLetters x k) L (datum i).1 (datum i).2

theorem commute (hu : ∀ i, u*x i=x (i+f)*u) (L i k : ℕ) :
    u * equation x L i k = equation x L i (k+f) * u := by
  have hh : ∀ j, u*shiftLetters x k j=shiftLetters x (k+f) j*u := by
    intro j
    unfold shiftLetters
    rw [hu,Nat.add_assoc]
  exact (intertwines hh _).2 _

theorem as_placed (x : ℕ → A) (B L i h : ℕ) :
    placed x B L i h = equation x L i (B+7-h-L-(datum i).1) := rfl

variable [CharP A 2]
variable {W : ℕ → AddSubgroup A}
variable {R V : Type} [Ring R] [AddCommGroup V] [Module R V]
    {F : ℕ → AddSubgroup V}

theorem equation_aug (g : Weights W x) (L i k : ℕ) : equation x L i k ∈ W 1 :=
  (g.shifted k).aug _ _

namespace Fox
variable (D : Fox W F R)

theorem step (g : Weights W x) (hu : u-1 ∈ W 1) (hc : ∀ i, u*x i=x (i+f)*u)
    {i : ℕ} (hz : ∀ k, D.ev (equation x L i k)=0) (k : ℕ) :
    D.d (equation x L i (k+f)) = D.ev u • D.d (equation x L i k) := by
  have hh := D.mul (equation x L i (k+f)) (u-1) hu
  rw [mul_sub,mul_one,map_sub,hz,zero_smul,sub_eq_zero] at hh
  rw [← hh,← commute hc,D.mul _ _ (equation_aug g _ _ _)]

theorem period (g : Weights W x) (hu : u-1 ∈ W 1) (hc : ∀ i, u*x i=x (i+f)*u)
    {i : ℕ} (hz : ∀ k, D.ev (equation x L i k)=0) (k r : ℕ) :
    D.d (equation x L i (k+r*f)) = D.ev u ^ r • D.d (equation x L i k) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,D.step g hu hc hz,ih,pow_succ',mul_smul]

theorem residue (g : Weights W x) (hu : u-1 ∈ W 1) (hc : ∀ i, u*x i=x (i+f)*u)
    {i : ℕ} (hz : ∀ k, D.ev (equation x L i k)=0) (k : ℕ) :
    D.d (equation x L i k) = D.ev u ^ (k/f) • D.d (equation x L i (k%f)) := by
  have hh := D.period g hu hc hz (k%f) (k/f)
  rwa [Nat.mul_comm (k/f),Nat.mod_add_div] at hh

end Fox
end

end UnitDistance.BinaryTower.DirectCode
