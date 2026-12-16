-- Specialized from UnitDistance.MixedTower.Overlap.LeadingNumerics (see lean/NOTICE).
-- Adapted from UnitDistance.PairOverlapLeadingNumerics (see lean/NOTICE).
module

public import UnitDistance.BinaryTower.ProfileDirect.Overlap.LeadingCollection
public import UnitDistance.BinaryTower.ProfileDirect.Overlap.Intervals

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

/-!
# Rational lower bound for the half-step leading integral

Both ends of each interval are kept until the final multiplication by
the signed coefficients. This avoids any loss from bounding individual
digamma terms before the common Euler constant cancels.
-/

noncomputable section
namespace UnitDistance.BinaryTower.ProfileDirect.Witness
namespace Intervals

open Digamma

def part (i k : Fin 4) : ℝ :=
  1 / pairOverlapBetaExponent i k +
    (center (pairOverlapBetaExponent i k) - center (s + i.val / 2) -
      center (s + k.val / 2)) / 2

theorem leading_eq (i j k l : Fin 4) :
    pairOverlapLeadingMean i j k l = Real.log 11025 + part i k + part j l := by
  have h (i k : Fin 4) :
      center (s + i.val / 2 + (s + k.val / 2)) =
        center (pairOverlapBetaExponent i k) + 1 / pairOverlapBetaExponent i k := by
    rw [← center_succ (pairOverlapBetaExponent_pos i k)]
    unfold pairOverlapBetaExponent
    rw [sub_add_cancel]
  have hi := h i k
  have hj := h j l
  unfold pairOverlapLeadingMean pairOverlapBetaLogMoment part
  rw [show (1:ℝ)/a = 11025 by norm_num [a]]
  unfold center at hi hj ⊢
  linarith only [hi,hj]

def partQ (lower upper : ℕ → ℚ) (i k : Fin 4) :=
  1 / eta (index i k) + (lower (et (index i k)) - upper (st i) - upper (st k)) / 2

theorem student_cast (i : Fin 4) : (student i : ℝ) = s + i.val / 2 := by
  simp [student,sQ,s]

theorem eta_cast (i k : Fin 4) :
    (eta (index i k) : ℝ) = pairOverlapBetaExponent i k := by
  unfold eta index pairOverlapBetaExponent sQ s
  push_cast
  ring

theorem part_window (i k : Fin 4) :
    (partQ lo hi i k : ℝ) ≤ part i k ∧ part i k ≤ (partQ hi lo i k : ℝ) := by
  have hs := student_window i
  have ht := student_window k
  have he := eta_window (index i k)
  rw [student_cast] at hs ht
  rw [eta_cast] at he
  unfold partQ part
  push_cast
  rw [eta_cast]
  constructor <;> linarith

def leadQ (lower upper : ℕ → ℚ) (i j k l : Fin 4) :=
  lower logIndex + partQ lower upper i k + partQ lower upper j l

theorem leading_window (i j k l : Fin 4) :
    (leadQ lo hi i j k l : ℝ) ≤ pairOverlapLeadingMean i j k l ∧
      pairOverlapLeadingMean i j k l ≤ (leadQ hi lo i j k l : ℝ) := by
  rw [leading_eq]
  unfold leadQ
  push_cast
  exact ⟨add_le_add (add_le_add log_window.1 (part_window i k).1) (part_window j l).1,
    add_le_add (add_le_add log_window.2 (part_window i k).2) (part_window j l).2⟩

def contribution (i j k l : Fin 4) : ℚ :=
  let c := pairOverlapPowerCoefficient i j * pairOverlapPowerCoefficient k l
  min (c * leadQ lo hi i j k l) (c * leadQ hi lo i j k l) /
    (eta (index i k) * eta (index j l))

theorem contribution_le (i j k l : Fin 4) :
    (contribution i j k l : ℝ) ≤
      ((pairOverlapPowerCoefficient i j : ℝ) * (pairOverlapPowerCoefficient k l : ℝ)) *
        (pairOverlapLeadingMean i j k l /
          (pairOverlapBetaExponent i k * pairOverlapBetaExponent j l)) := by
  unfold contribution
  push_cast
  rw [eta_cast,eta_cast,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (mul_pos (pairOverlapBetaExponent_pos i k)
    (pairOverlapBetaExponent_pos j l)).le
  rcases le_total 0 ((pairOverlapPowerCoefficient i j : ℝ) *
      (pairOverlapPowerCoefficient k l : ℝ)) with h|h
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (leading_window i j k l).1 h)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left (leading_window i j k l).2 h)

def sum4 (f : Fin 4 → ℚ) := f 0 + (f 1 + (f 2 + f 3))

theorem sum4_eq (f : Fin 4 → ℚ) : sum4 f = ∑ i, f i := by
  simp [sum4,Fin.sum_univ_succ]

def total : ℚ := sum4 fun i => sum4 fun j => sum4 fun k => sum4 fun l => contribution i j k l

set_option maxHeartbeats 15000000 in
theorem lower : (527059373000 : ℚ) / 10^9 ≤ total := by decide +kernel

end Intervals

open Intervals in
theorem pairOverlapLeadingNumerical_lower :
    (527059373000 : ℝ) / 10^9 ≤ pairOverlapLeadingTotal := by
  have h : (((527059373000 : ℚ) / 10^9 : ℚ) : ℝ) ≤ (total : ℝ) := Rat.cast_le.mpr lower
  push_cast at h
  refine le_trans h ?_
  unfold total pairOverlapLeadingTotal
  simp_rw [sum4_eq]
  push_cast
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => contribution_le i j k l

end UnitDistance.BinaryTower.ProfileDirect.Witness
