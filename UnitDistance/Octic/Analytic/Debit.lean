module

public import UnitDistance.Octic.Numerics.LogConstants
public import UnitDistance.RelativeResidueFixedBase
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

@[expose] public section
set_option autoImplicit false

/-!
# One zeta value suffices

Budget the primes of norms 9 and 25 separately. For every other norm the
same Euler product controls both the main term and the prime remainder.
This isolated calculation recovers the precision needed at 1.043974.
-/

noncomputable section

open NumberField IsDedekindDomain UnitDistance.NumberFieldAnalysis

namespace UnitDistance.Octic

private theorem log_le_halfPower {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ x ^ ((1:ℝ)/2) := by
  have h := Real.log_le_sub_one_of_pos
    (by positivity : 0 < x ^ ((1:ℝ)/2) / 2)
  rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hx] at h
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem debit_weight_le_euler {q : ℕ} (hq : 1 < q) {s : ℝ}
    (hs : 0 < s) (hupper : s ≤ 3/2) :
    primeDebitWeight q ≤ (4:ℝ)/3 * primeEulerLog q s := by
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hx : 0 < (q:ℝ) := by linarith
  have hn : 0 < (q:ℝ)^2 - 1 := by nlinarith
  have haux : Real.log q * (q:ℝ)^s ≤ (q:ℝ)^2 := by
    calc
      _ ≤ (q:ℝ)^((1:ℝ)/2) * (q:ℝ)^s :=
        mul_le_mul_of_nonneg_right (log_le_halfPower hx) (by positivity)
      _ = (q:ℝ)^((1:ℝ)/2 + s) := (Real.rpow_add hx _ _).symm
      _ ≤ (q:ℝ)^((2:ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = _ := Real.rpow_two _
  have hlog := Real.log_le_sub_one_of_pos (sub_pos.mpr (prime_rpow_lt_one hq hs))
  calc
    _ ≤ (4:ℝ)/3 * (q:ℝ)^(-s) := by
      rw [primeDebitWeight, Real.rpow_neg hx.le, ← div_eq_mul_inv]
      apply (div_le_div_iff₀ hn (by positivity)).mpr
      nlinarith
    _ ≤ _ := by unfold primeEulerLog; linarith

theorem normalizedDebit_le_log (E : Type*) [Field E] [NumberField E]
    {s : ℝ} (hs : 1 < s) (hupper : s ≤ 3/2) :
    normalizedPrimeDebit E ≤ (4:ℝ)/3 *
      (Real.log (dedekindZeta E s).re / (Module.finrank ℚ E : ℝ)) := by
  have h := hasSum_le
    (fun P : HeightOneSpectrum (𝓞 E) =>
      debit_weight_le_euler (primeIdeal_absNorm_gt_one E P) (by linarith : 0 < s) hupper)
    (summable_primeDebit E).hasSum ((dedekindZeta_log_hasSum E hs).mul_left ((4:ℝ)/3))
  rw [normalizedPrimeDebit, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (by positivity)

/-- Remove the two largest contributions before using the generic bound. -/
theorem normalizedDebit_le_remainder (E : Type*) [Field E] [NumberField E]
    {s : ℝ} (hs : 1 < s) (hupper : s ≤ 3/2) :
    normalizedPrimeDebit E ≤
      (4:ℝ)/3 * (Real.log (dedekindZeta E s).re / (Module.finrank ℚ E : ℝ) -
        (normalizedPrimeNormCount E 9 * primeEulerLog 9 s +
         normalizedPrimeNormCount E 25 * primeEulerLog 25 s)) +
      normalizedPrimeNormCount E 9 * primeDebitWeight 9 +
      normalizedPrimeNormCount E 25 * primeDebitWeight 25 := by
  have h := ((normalizedPrimeNormCount_euler_hasSum E hs).mul_left ((4:ℝ)/3)).sub
    (normalizedPrimeDebit_hasSum E)
  have h' := h.summable.sum_le_tsum ({7,23} : Finset ℕ) (by
    intro n _
    have he := debit_weight_le_euler (show 1 < n+2 by omega) (by linarith : 0 < s) hupper
    have hmul := mul_le_mul_of_nonneg_left he (normalizedPrimeNormCount_mem E (by omega : 1<n+2)).1
    push_cast at hmul
    exact sub_nonneg.mpr (by linarith))
  rw [h.tsum_eq] at h'
  norm_num [Finset.sum_insert,Finset.sum_singleton] at h'
  linarith

set_option maxRecDepth 8000 in
theorem gamma_lower : (57:ℝ)/100 < Real.eulerMascheroniConstant := by
  have h := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 80
  have hh : (49654:ℚ)/10000 < harmonic 80 := by decide +kernel
  have hH := (Rat.cast_lt (K := ℝ)).mpr hh
  push_cast at hH
  have hl := Sqrt241.Numerics.log_le_of_logHi_le (y := 81) (hi := 43945/10000)
    (by norm_num) (by decide +kernel)
  push_cast at hl
  rw [Real.eulerMascheroniSeq] at h
  norm_num only [Nat.cast_ofNat,show (80:ℝ)+1=81 by norm_num] at h
  linarith

/-- A pair of bounds obtained from a single estimate on the product with
three Euler factors omitted. -/
def ZetaBound (E : Type*) [Field E] [NumberField E] : Prop :=
  Real.log (dedekindZeta E ((1 + 1/10000000 : ℝ) : ℂ)).re /
    (Module.finrank ℚ E : ℝ) ≤ (1986580:ℝ)/100000000 ∧
  normalizedPrimeDebit E ≤ 44/10000

theorem ceiling_of_zeta_bound (E : Type*) [Field E] [NumberField E]
    (hE : ZetaBound E) :
    fixedBaseResidueCeiling E Witness.logRD (1/10000000) < Witness.ceiling := by
  have hfour : Real.log (4 * Real.pi) = 2 * Real.log 2 + Real.log Real.pi := by
    rw [Real.log_mul (by norm_num : (4:ℝ) ≠ 0) Real.pi_pos.ne',
      show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  obtain ⟨hz,hd⟩ := hE
  rw [fixedBaseResidueCeiling, Witness.ceiling, hfour]
  linarith [Witness.Bounds.logRD_bounds.2, Witness.Bounds.log_two_bounds.1,
    Witness.Bounds.log_pi_bounds.1, gamma_lower]

end UnitDistance.Octic
