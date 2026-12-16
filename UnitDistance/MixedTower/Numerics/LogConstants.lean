-- Adapted from UnitDistance.Sqrt241.Numerics.LogConstants (see lean/NOTICE).
module

public import UnitDistance.MixedTower.Witness
public import UnitDistance.Sqrt241.Numerics.RatLog
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
set_option backward.privateInPublic true


/-!
# Logarithm bounds for the octic certificate

Each rational comparison with a logarithm enclosure uses kernel evaluation.
-/

open UnitDistance.Sqrt241.Numerics

namespace UnitDistance.MixedTower.Witness.Bounds

theorem log_two_bounds :
    (693147180559945309 / 10 ^ 18 : ℝ) ≤ Real.log 2 ∧
      Real.log 2 ≤ (693147180559945310 / 10 ^ 18 : ℝ) := by
  have h1 := log_ge_of_le_logLo (y := 2) (lo := 693147180559945309 / 10 ^ 18)
    (by norm_num) (by decide +kernel)
  have h2 := log_le_of_logHi_le (y := 2) (hi := 693147180559945310 / 10 ^ 18)
    (by norm_num) (by decide +kernel)
  push_cast at h1 h2
  exact ⟨h1, h2⟩

theorem log_disc_bounds :
    (21793478651092822869 / 10 ^ 18 : ℝ) ≤ Real.log 2916000000 ∧
      Real.log 2916000000 ≤ (21793478651092822873 / 10 ^ 18 : ℝ) := by
  have h1 := log_ge_of_le_logLo (y := 2916000000) (lo := 21793478651092822869 / 10 ^ 18)
    (by norm_num) (by decide +kernel)
  have h2 := log_le_of_logHi_le (y := 2916000000) (hi := 21793478651092822873 / 10 ^ 18)
    (by norm_num) (by decide +kernel)
  push_cast at h1 h2
  exact ⟨h1, h2⟩

theorem log_15_bounds :
    (2708050201102210063 / 10 ^ 18 : ℝ) ≤ Real.log 15 ∧
      Real.log 15 ≤ (2708050201102210067 / 10 ^ 18 : ℝ) := by
  have h1 := log_ge_of_le_logLo (y := 15) (lo := 2708050201102210063 / 10 ^ 18)
    (by norm_num) (by decide +kernel)
  have h2 := log_le_of_logHi_le (y := 15) (hi := 2708050201102210067 / 10 ^ 18)
    (by norm_num) (by decide +kernel)
  push_cast at h1 h2
  exact ⟨h1, h2⟩

theorem log_pi_bounds :
    (1144729885849400174 / 10 ^ 18 : ℝ) ≤ Real.log Real.pi ∧
      Real.log Real.pi ≤ (1144729885849400175 / 10 ^ 18 : ℝ) := by
  have hlo : (314159265358979323846 / 10 ^ 20 : ℝ) < Real.pi := by
    have h := Real.pi_gt_d20
    norm_num at h ⊢
    linarith
  have hhi : Real.pi < (314159265358979323847 / 10 ^ 20 : ℝ) := by
    have h := Real.pi_lt_d20
    norm_num at h ⊢
    linarith
  have h1 := log_ge_of_le_logLo (y := 314159265358979323846 / 10 ^ 20)
    (lo := 1144729885849400174 / 10 ^ 18) (by norm_num) (by decide +kernel)
  have h2 := log_le_of_logHi_le (y := 314159265358979323847 / 10 ^ 20)
    (hi := 1144729885849400175 / 10 ^ 18) (by norm_num) (by decide +kernel)
  have m1 := Real.log_lt_log (by norm_num) hlo
  have m2 := Real.log_lt_log Real.pi_pos hhi
  push_cast at h1 h2
  constructor <;> linarith

theorem logRD_bounds :
    (456233993142960 / 10 ^ 14 : ℝ) ≤ logRD ∧ logRD ≤ (456233993142961 / 10 ^ 14 : ℝ) := by
  have h2 := log_two_bounds
  have h3 := log_disc_bounds
  have h5 := log_15_bounds
  unfold logRD ambientLog
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]

theorem log_four_delta_bounds :
    (-3912023005428146060 / 10 ^ 18 : ℝ) ≤ Real.log (4 * compactDelta) ∧
      Real.log (4 * compactDelta) ≤ (-3912023005428146056 / 10 ^ 18 : ℝ) := by
  have h1 := log_ge_of_le_logLo (y := 1 / 50) (lo := -3912023005428146060 / 10 ^ 18)
    (by norm_num) (by decide +kernel)
  have h2 := log_le_of_logHi_le (y := 1 / 50) (hi := -3912023005428146056 / 10 ^ 18)
    (by norm_num) (by decide +kernel)
  have he : 4 * compactDelta = (1 / 50 : ℝ) := by norm_num [compactDelta]
  rw [he]
  push_cast at h1 h2
  exact ⟨h1, h2⟩

theorem log_one_add_increment_bounds :
    (43849171832106179 / 10 ^ 18 : ℝ) ≤ Real.log (1 + increment) ∧
      Real.log (1 + increment) ≤ (43849171832106200 / 10 ^ 18 : ℝ) := by
  have h1 := log_ge_of_le_logLo (y := 1044824754 / 1000000000) (lo := 43849171832106179 / 10 ^ 18)
    (by norm_num) (by decide +kernel)
  have h2 := log_le_of_logHi_le (y := 1044824754 / 1000000000) (hi := 43849171832106200 / 10 ^ 18)
    (by norm_num) (by decide +kernel)
  have he : 1 + increment = (1044824754 / 1000000000 : ℝ) := by norm_num [increment]
  rw [he]
  push_cast at h1 h2
  exact ⟨h1, h2⟩

end UnitDistance.MixedTower.Witness.Bounds
