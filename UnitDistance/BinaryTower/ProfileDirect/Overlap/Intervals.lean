-- Specialized from UnitDistance.MixedTower.Overlap.Intervals (see lean/NOTICE).
module

public import UnitDistance.BinaryTower.ProfileDirect.Overlap.DigammaWindow
public import UnitDistance.Sqrt241.Numerics.RatLog

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

noncomputable section

namespace UnitDistance.BinaryTower.ProfileDirect.Witness.Intervals
open Digamma

def lo (z : ℕ) : ℚ := (z : ℚ) / 10^12
def hi (z : ℕ) : ℚ := ((z:ℚ)+1) / 10^12

def check (x : ℚ) (z m : ℕ) : Bool :=
  let d := x - 1 - m
  decide (0 ≤ d ∧ d ≤ 1 ∧ lo z ≤ approx d m 63 11 ∧
    approx d m 63 11 + term d 64 11 ≤ hi z)

theorem check_sound (x : ℚ) (z m : ℕ) (h : check x z m = true) :
    (lo z : ℝ) ≤ center x ∧ center x ≤ (hi z : ℝ) := by
  let d := x - 1 - m
  simp only [check,decide_eq_true_eq] at h
  obtain ⟨hd,hd1,hl,hu⟩ := h
  have he := enclosure d hd hd1 m 63 11 (by decide) (by decide)
  rw [show 1 + d + m = x by unfold d; ring] at he
  norm_num only [Nat.cast_ofNat,show (1:ℚ)+63=64 by norm_num] at he
  exact ⟨(Rat.cast_le.mpr hl).trans he.1,he.2.trans (Rat.cast_le.mpr hu)⟩

def sQ : ℚ := 23 / 20
def student (i : Fin 4) : ℚ := sQ + (i.val : ℚ) / 2
def eta (j : Fin 7) : ℚ := 2*sQ - 1 + (j.val : ℚ) / 2

def index (i k : Fin 4) : Fin 7 := ⟨i.val + k.val, by omega⟩

def st : Fin 4 → ℕ := ![222888986925, 745327742485, 1092454204316, 1351388348546]
def et : Fin 7 → ℕ := ![408024776034, 862207098195, 1177255545265, 1417762653750,
  1612038153961, 1774905510893, 1915068456991]

theorem student_window (i : Fin 4) :
    (lo (st i) : ℝ) ≤ center (student i) ∧ center (student i) ≤ (hi (st i) : ℝ) := by
  apply check_sound _ _ (i.val / 2)
  fin_cases i <;> decide +kernel

theorem eta_window (j : Fin 7) :
    (lo (et j) : ℝ) ≤ center (eta j) ∧ center (eta j) ≤ (hi (et j) : ℝ) := by
  apply check_sound _ _ (j.val / 2)
  fin_cases j <;> decide +kernel

def logIndex : ℕ := 9307920700315

theorem log_window :
    (lo logIndex : ℝ) ≤ Real.log 11025 ∧ Real.log 11025 ≤ (hi logIndex : ℝ) := by
  have h := UnitDistance.Sqrt241.Numerics.log_ge_of_le_logLo
    (y := 11025) (lo := lo logIndex) (by norm_num) (by decide +kernel)
  have h' := UnitDistance.Sqrt241.Numerics.log_le_of_logHi_le
    (y := 11025) (hi := hi logIndex) (by norm_num) (by decide +kernel)
  simpa only [Rat.cast_ofNat] using And.intro h h'

end UnitDistance.BinaryTower.ProfileDirect.Witness.Intervals
