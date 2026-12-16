module

public import UnitDistance.MixedTower.Analytic.ExceptionPrice
public import UnitDistance.MixedTower.Numerics.LogConstants
public import UnitDistance.PrimeNormCountLimits

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1995000000

/-!
# Uniform Euler bound from the four mixed local types

The four terms are charged explicitly. The rest are compared at the
cutoff 150000000000 to the Gaussian budget, with no sum over Dirichlet series
of individual characters.
-/

noncomputable section
namespace UnitDistance.MixedTower.Analytic
open NumberFieldAnalysis Sqrt241.Numerics Octic.Critical

set_option maxRecDepth 64000 in
private theorem gamma_lower : (5762:ℝ)/10000 < Real.eulerMascheroniConstant := by
  have h := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 512
  have hh : (681651:ℚ)/100000 < harmonic 512 := by decide +kernel
  have hH := (Rat.cast_lt (K := ℝ)).mpr hh
  push_cast at hH
  have hl := Sqrt241.Numerics.log_le_of_logHi_le (y := 513) (hi := 624028/100000)
    (by norm_num) (by decide +kernel)
  push_cast at hl
  rw [Real.eulerMascheroniSeq] at h
  norm_num only [Nat.cast_ofNat,show (512:ℝ)+1=513 by norm_num] at h
  linarith

theorem cap_upper : cap Witness.logRD ≤ 381/1000 := by
  have h8 : Real.log (8 * Real.pi) = 3 * Real.log 2 + Real.log Real.pi := by
    rw [Real.log_mul (by norm_num : (8:ℝ) ≠ 0) Real.pi_pos.ne',
      show (8:ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  unfold cap
  linarith [Witness.Bounds.logRD_bounds.2, Witness.Bounds.log_two_bounds.1,
    Witness.Bounds.log_pi_bounds.1, gamma_lower]

theorem euler_tail {q : ℕ} (hq : 150000000000 ≤ q) {s : ℝ} (hs : 1 ≤ s) :
    primeEulerLog q s ≤ cost q / 9950000 := by
  have hn : 150000000000 ≤ (q:ℝ) := by exact_mod_cast hq
  have hr : 387298 ≤ Real.sqrt q := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
    omega
  have hl : 2573/100 ≤ Real.log q := by
    have h := log_ge_of_le_logLo (y := 150000000000) (lo := 2573/100)
      (by norm_num) (by decide +kernel)
    push_cast at h
    exact h.trans (Real.log_le_log (by norm_num) hn)
  have hm : 9950000 ≤ Real.log q * (Real.sqrt q+1) := by
    nlinarith
  have hpos : 0 < Real.sqrt q-1 := by linarith
  have heq : (q:ℝ)-1 = (Real.sqrt q-1)*(Real.sqrt q+1) := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q)]
  refine (euler_upper (by omega : 1 < q) hs).trans ?_
  rw [cost, heq]
  have hp : 0 < Real.sqrt q+1 := by positivity
  field_simp
  nlinarith

theorem small_cost :
    (108:ℝ)/1000 ≤ cost 81/32 + cost 25/16 + cost 2401/4 := by
  have h9 := log_ge_of_le_logLo (y := 81) (lo := 439444/100000)
    (by norm_num) (by decide +kernel)
  have h25 := log_ge_of_le_logLo (y := 25) (lo := 321887/100000)
    (by norm_num) (by decide +kernel)
  have h7 := log_ge_of_le_logLo (y := 2401) (lo := 778364/100000)
    (by norm_num) (by decide +kernel)
  push_cast at h9 h25 h7
  have a : Real.sqrt 81 = 9 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have b : Real.sqrt 25 = 5 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have c : Real.sqrt 2401 = 49 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  simp only [cost,a,b,c]
  linarith

private theorem factor {q : ℕ} (hq : 1 < q) {s : ℝ} (hs : 1 ≤ s)
    (v : ℚ) (h : -v ≤ logLo (1-(q : ℚ)⁻¹)) : primeEulerLog q s ≤ (v:ℝ) := by
  refine (primeEulerLog_antitone_exponent hq zero_lt_one hs).trans ?_
  have ht : (1:ℚ) < q := by exact_mod_cast hq
  have hl := log_ge_of_le_logLo (sub_pos.mpr (inv_lt_one_of_one_lt₀ ht)) h
  push_cast at hl
  rw [primeEulerLog,Real.rpow_neg_one]
  linarith

theorem small_euler {s : ℝ} (hs : 1 ≤ s) :
    primeEulerLog 81 s / 32 + primeEulerLog 25 s / 16 +
    primeEulerLog 2401 s / 4 + 5 * primeEulerLog 256 s / 32768 ≤ 3044321/1000000000 := by
  have h3 := factor (q := 81) (by decide) hs (124225200/10^10) (by decide +kernel)
  have h5 := factor (q := 25) (by decide) hs (408219946/10^10) (by decide +kernel)
  have h7 := factor (q := 2401) (by decide) hs (4165799/10^10) (by decide +kernel)
  have h2 := factor (q := 256) (by decide) hs (39138994/10^10) (by decide +kernel)
  push_cast at h3 h5 h7 h2
  linarith

/-- Any increase in the dyadic density above the small-density case costs at
most the allowance `t` from the lower root discriminant. -/
theorem charge {t : ℝ} (ht : 0 ≤ t) (beta : ℕ → ℝ) (hb : ∀ q, beta q ∈ Set.Icc (0:ℝ) 1)
    (h3 : beta 79 = 1/32) (h25 : beta 23 = 1/16)
    (h7 : beta 2399 = 1/4) (h2 : beta 254 ≤ (5 + 1/40)/32768 + 200*t)
    (hsparse : ∀ q, q+2 < 150000000000 → q+2 ≠ 81 → q+2 ≠ 25 → q+2 ≠ 2401 →
      q+2 ≠ 256 → q+2 ∉ Detector.exceptions → beta q = 0)
    (hsum : Summable (fun q : ℕ => beta q*cost (q+2)))
    (hcap : (∑' q : ℕ, beta q*cost (q+2)) ≤ cap Witness.logRD)
    {s : ℝ} (hs : 1 < s) :
    (∑' q, beta q*primeEulerLog (q+2) s) < 30443525/10000000000 + t := by
  have hg (q : ℕ) := primeEulerLog_nonneg (q := q+2) (by omega) (zero_lt_one.trans hs)
  have ha : Summable (fun q => beta q*primeEulerLog (q+2) s) := by
    apply (summable_primeEulerLog_all_norms hs).of_nonneg_of_le
    · exact fun q => mul_nonneg (hb q).1 (hg q)
    · exact fun q => mul_le_of_le_one_left (hg q) (hb q).2
  have he := compare_with_exceptions {79,23,2399,254} ha hsum
    (fun q => mul_nonneg (hb q).1 (hg q))
    (fun q => mul_nonneg (hb q).1 (cost_pos (q := (q:ℝ)+2) (by linarith [Nat.cast_nonneg (α := ℝ) q])).le)
    (exception_price hb hs.le) (by
    intro q hq hbad
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    by_cases hqt : q+2 < 150000000000
    · rw [hsparse q hqt (by omega) (by omega) (by omega) (by omega)
        (fun h => hbad (Detector.mem_exceptionIndices q h))]
      simp
    · have ht := euler_tail (q := q+2) (by omega) hs.le
      push_cast at ht
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left ht (hb q).1)
  norm_num [Finset.sum_insert,h3,h25,h7] at he
  have hq := factor (q := 256) (by decide) hs.le (39138994/10^10) (by decide +kernel)
  push_cast at hq
  have hd : beta 254 * primeEulerLog 256 s ≤
      5 * primeEulerLog 256 s / 32768 + 3/1000000000 + t := by
    have h0 : 0 ≤ primeEulerLog 256 s := hg 254
    have hm := mul_le_mul_of_nonneg_right h2 h0
    nlinarith [mul_le_mul_of_nonneg_left hq ht]
  have hc : 0 ≤ beta 254 * cost 256 :=
    mul_nonneg (hb 254).1 (cost_pos (q := 256) (by norm_num)).le
  linarith [hcap.trans cap_upper, small_cost, small_euler hs.le]

end UnitDistance.MixedTower.Analytic
