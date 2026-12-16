module

public import UnitDistance.Octic.Short.Rank

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Graded subspaces and shifted right multiplication

A subspace in degree n is represented by its full inverse image in the nth
augmentation power. The image and kernel below are those of the induced
graded maps. This convention keeps the products inside the group algebra.
-/

noncomputable section
namespace UnitDistance.Octic.Short
open GroupAugmentation

variable {P : Type} [Group P]

structure Graded (P : Type) [Group P] where
  sub : ℕ → Submodule K (R P)
  lo : ∀ n, Fil P (n+1) ≤ sub n
  hi : ∀ n, sub n ≤ Fil P n

namespace Graded

def full (P : Type) [Group P] : Graded P :=
  ⟨Fil P, power_succ_le _ _, fun _ => le_rfl⟩

variable (E : Graded P)

def dim (n : ℕ) : ℝ := rd (E.sub n) - rd (Fil P (n+1))

def H (N : ℕ) (t : ℝ) := series N t E.dim

theorem full_H (P : Type) [Group P] (N : ℕ) (t : ℝ) :
    (full P).H N t = FilteredHilbert.value K (R P) (Fil P) N t := rfl

theorem dim_zero {N : ℕ} (hN : Fil P N = ⊥) (n : ℕ) (hn : N ≤ n) : E.dim n = 0 := by
  have he : E.sub n = ⊥ := bot_unique ((E.hi n).trans
    ((power_antitone K P hn).trans hN.le))
  have hp : Fil P (n+1) = ⊥ := bot_unique
    ((power_antitone K P (by omega : N ≤ n+1)).trans hN.le)
  rw [dim, he, hp, sub_self]

variable {d : ℕ} {g : P} (hg : letter g ∈ Fil P d)

def annihilator (hg : letter g ∈ Fil P d) : Graded P where
  sub n := E.sub n ⊓ (Fil P (n+d+1)).comap (rightMul (letter g))
  lo n := by
    intro x hx
    refine ⟨E.lo n hx, ?_⟩
    change x * letter g ∈ Fil P (n+d+1)
    rw [show n+d+1 = n+1+d by omega]
    exact mul_mem_add K P hx hg
  hi n := inf_le_left.trans (E.hi n)

theorem ann_mem (n : ℕ) (x : R P) :
    x ∈ (E.annihilator hg).sub n ↔ x ∈ E.sub n ∧ x * letter g ∈ Fil P (n+d+1) := Iff.rfl

def times (hg : letter g ∈ Fil P d) : Graded P where
  sub n := if d ≤ n then
    (E.sub (n-d)).map (rightMul (letter g)) ⊔ Fil P (n+1) else Fil P (n+1)
  lo n := by split <;> first | exact le_sup_right | exact le_rfl
  hi n := by
    split
    · rename_i h
      refine sup_le ?_ (power_succ_le _ _ _)
      rintro _ ⟨x,hx,rfl⟩
      have hm := mul_mem_add K P (E.hi _ hx) hg
      rwa [Nat.sub_add_cancel h] at hm
    · exact power_succ_le _ _ _

theorem times_sub (n : ℕ) : (E.times hg).sub (n+d) =
    (E.sub n).map (rightMul (letter g)) ⊔ Fil P (n+d+1) := by
  simp [times]

theorem times_mem (n : ℕ) {x : R P} (hx : x ∈ E.sub n) :
    x * letter g ∈ (E.times hg).sub (n+d) := by
  rw [times_sub]
  exact Submodule.mem_sup_left ⟨x,hx,rfl⟩

theorem times_low (n : ℕ) (hn : n < d) :
    (E.times hg).sub n = Fil P (n+1) := by simp [times,hn.not_ge]

variable [FiniteDimensional K (R P)]

theorem dim_nonneg (n : ℕ) : 0 ≤ E.dim n := sub_nonneg.mpr (rd_mono (E.lo n))

theorem dim_times (n : ℕ) :
    (E.times hg).dim (n+d) = E.dim n - (E.annihilator hg).dim n := by
  rw [dim, times_sub, rd_relative]
  unfold dim annihilator
  dsimp
  ring

theorem H_times {N : ℕ} (hN : Fil P N = ⊥) {t : ℝ} :
    (E.times hg).H N t = t^d * (E.H N t - (E.annihilator hg).H N t) := by
  have hz : series d t (E.times hg).dim = 0 := by
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [dim, times_low _ _ _ (Finset.mem_range.mp hn), sub_self, zero_mul]
  rw [H,series_shift N t d ((E.times hg).dim_zero hN),hz,zero_add]
  simp only [dim_times,H,series_sub]

end Graded
end UnitDistance.Octic.Short
