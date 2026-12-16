module

public import UnitDistance.Octic.Short.Stable

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Bounds on the graded right images and their common annihilator

The comparison is one-sided for arbitrary group elements. No assumptions
on their orders or pairwise commutators enter the argument.
-/

noncomputable section
namespace UnitDistance.Octic.Short
open GroupAugmentation

variable {P : Type} [Group P] [FiniteDimensional K (R P)]
  {N : ℕ} (hN : Fil P N = ⊥) {t : ℝ} (ht : 0 ≤ t)

namespace Probe

variable {d : ℕ} (p : Probe P d) {E : Graded P} {g : P}

include hN ht

theorem ann_bound (hst : p.stable E) (hd : 1 ≤ d) (hg : letter g ∈ Fil P d)
    (h : p.φ (letter g) = 1) :
    (E.annihilator hg).H N t ≤ (t^d / (1+t^d)) * E.H N t := by
  have he : (E.annihilator hg).H N t ≤ t^d * (E.H N t - (E.annihilator hg).H N t) := by
    unfold Graded.H
    rw [← series_sub]
    refine series_shift_upper _ _ ht d ((E.annihilator hg).dim_zero hN)
      (fun n hn => p.ann_low hg h n hn) ?_
    intro n
    rw [← E.dim_times hg]
    exact sub_le_sub (rd_mono (p.ann_le_times hst hd hg h n)) le_rfl
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

theorem times_bound (hst : p.stable E) (hd : 1 ≤ d) (hg : letter g ∈ Fil P d)
    (h : p.φ (letter g) = 1) :
    (t^d / (1+t^d)) * E.H N t ≤ (E.times hg).H N t := by
  rw [E.H_times hg hN]
  have hh := ann_bound hN ht p hst hd hg h
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hh
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hh (pow_nonneg ht d)]

end Probe

namespace Graded

variable (E U : Graded P)

def join : Graded P where
  sub n := E.sub n ⊔ U.sub n
  lo n := (E.lo n).trans le_sup_left
  hi n := sup_le (E.hi n) (U.hi n)

variable {g : P}

include hN ht in
theorem join_bound {d : ℕ} (hg : letter g ∈ Fil P d)
    (hkill : ∀ n, ∀ x ∈ E.sub n, x * letter g ∈ Fil P (n+d+1)) :
    t^d * E.H N t + (U.times hg).H N t ≤ t^d * (E.join U).H N t := by
  have h (n : ℕ) : E.dim n + (U.dim n - (U.annihilator hg).dim n) ≤ (E.join U).dim n := by
    have hi : E.sub n ⊓ U.sub n ≤ (U.annihilator hg).sub n := by
      intro x hx
      exact ⟨hx.2, hkill n x hx.1⟩
    have h' := rd_mono hi
    simp only [dim, join]
    linarith [rd_sup (E.sub n) (U.sub n)]
  rw [H_times U hg hN,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht d)
  have hv := series_mono N _ ht h
  rw [series_add, series_sub] at hv
  exact hv

end Graded
end UnitDistance.Octic.Short
