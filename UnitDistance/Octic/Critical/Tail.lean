module

public import UnitDistance.Octic.Critical.Budget
public import UnitDistance.Octic.Analytic.Euler
public import UnitDistance.PrimeBudget

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 950000

/-!
# From the critical-line budget to an Euler product estimate

The four known norms consume part of the budget. The remaining norms will
all be at least 1500², where each unit of budget buys at most 1/21750 in
the normalized logarithm. The comparison holds uniformly down to s = 1.
-/

noncomputable section
namespace UnitDistance.Octic.Critical
open NumberFieldAnalysis Sqrt241.Numerics

theorem cap_upper : cap Witness.logRD ≤ 54/100 := by
  have h8 : Real.log (8 * Real.pi) = 3 * Real.log 2 + Real.log Real.pi := by
    rw [Real.log_mul (by norm_num : (8:ℝ) ≠ 0) Real.pi_pos.ne',
      show (8:ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  unfold cap
  linarith [Witness.Bounds.logRD_bounds.2, Witness.Bounds.log_two_bounds.1,
    Witness.Bounds.log_pi_bounds.1, gamma_lower]

theorem euler_upper {q : ℕ} (hq : 1 < q) {s : ℝ} (hs : 1 ≤ s) :
    primeEulerLog q s ≤ 1 / ((q:ℝ)-1) := by
  refine (primeEulerLog_antitone_exponent hq zero_lt_one hs).trans ?_
  have h : (1:ℝ) < q := by exact_mod_cast hq
  have h0 : 0 < (q:ℝ) := by linarith
  have h1 := sub_pos.mpr h
  have h2 := sub_pos.mpr (inv_lt_one_of_one_lt₀ h)
  unfold primeEulerLog
  rw [Real.rpow_neg h0.le, Real.rpow_one, ← Real.log_inv]
  refine (Real.log_le_sub_one_of_pos (inv_pos.mpr h2)).trans_eq ?_
  have he : 1 - (q:ℝ)⁻¹ = ((q:ℝ)-1)/q := by field_simp
  rw [he, inv_div]
  field_simp
  ring

theorem euler_tail {q : ℕ} (hq : 2250000 ≤ q) {s : ℝ} (hs : 1 ≤ s) :
    primeEulerLog q s ≤ cost q / 21750 := by
  have hn : 2250000 ≤ (q:ℝ) := by exact_mod_cast hq
  have hr : 1500 ≤ Real.sqrt q := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
    exact hq
  have hl : 29/2 ≤ Real.log q := by
    have h := log_ge_of_le_logLo (y := 2250000) (lo := 29/2)
      (by norm_num) (by decide +kernel)
    push_cast at h
    exact h.trans (Real.log_le_log (by norm_num) hn)
  have hm : 21750 ≤ Real.log q * (Real.sqrt q+1) := by
    nlinarith
  have hpos : 0 < Real.sqrt q-1 := by linarith
  have heq : (q:ℝ)-1 = (Real.sqrt q-1)*(Real.sqrt q+1) := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q)]
  refine (euler_upper (by omega : 1 < q) hs).trans ?_
  rw [cost, heq]
  have hp : 0 < Real.sqrt q+1 := by positivity
  field_simp
  <;> nlinarith

theorem small_cost :
    (247:ℝ)/1000 ≤ cost 9/8 + cost 25/8 + cost 2401/16 := by
  have h9 := log_ge_of_le_logLo (y := 9) (lo := 219/100)
    (by norm_num) (by decide +kernel)
  have h25 := log_ge_of_le_logLo (y := 25) (lo := 321/100)
    (by norm_num) (by decide +kernel)
  have h7 := log_ge_of_le_logLo (y := 2401) (lo := 778/100)
    (by norm_num) (by decide +kernel)
  push_cast at h9 h25 h7
  have a : Real.sqrt 9 = 3 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have b : Real.sqrt 25 = 5 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have c : Real.sqrt 2401 = 49 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  simp only [cost,a,b,c]
  linarith

end UnitDistance.Octic.Critical
