module

public import UnitDistance.Octic.Analytic.Debit
public import UnitDistance.GaloisPrimeNormCounts

@[expose] public section
set_option autoImplicit false

/-!
# Restoring the Euler factors at 2, 3 and 5

The fixed finite layer has local types (256,16), (4,2) and (4,2).
Use the complete zeta function of this field, even at the dyadic places.
-/

noncomputable section
open NumberField UnitDistance.NumberFieldAnalysis UnitDistance.Sqrt241.Numerics

namespace UnitDistance.Octic

def abscissa : ℝ := 1 + 1/10000000

private theorem factor_upper (q : ℕ) (L U : ℚ) (hq : 0 < (q:ℚ)) (hL : 1 < L)
    (hpow : logHi L ≤ (1 + 1/10000000) * logLo q)
    (hlog : -U ≤ logLo (1 - L⁻¹)) :
    primeEulerLog q abscissa ≤ (U:ℝ) := by
  have h := le_rpow_of_logs hq (zero_lt_one.trans hL) (by norm_num) hpow
  push_cast at h
  have hL' : (1:ℝ) < L := by exact_mod_cast hL
  have h0 : (0:ℚ) < 1 - L⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hL)
  have hlo := log_ge_of_le_logLo h0 hlog
  push_cast at hlo
  have hi : (L:ℝ) ≤ (q:ℝ)^abscissa := h
  have hle : 1 - (L:ℝ)⁻¹ ≤ 1 - (q:ℝ)^(-abscissa) := by
    rw [Real.rpow_neg (by positivity)]
    exact sub_le_sub_left (by simpa only [one_div] using
      one_div_le_one_div_of_le (by linarith : (0:ℝ) < L) hi) _
  have hmono := Real.log_le_log
    (sub_pos.mpr (inv_lt_one_of_one_lt₀ hL')) hle
  unfold primeEulerLog
  linarith

theorem factor_9 : primeEulerLog 9 abscissa ≤ 1177830106/10^10 := by
  have h := factor_upper 9 (900000187/10^8) (1177830106/10^10)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  push_cast at h
  exact h

theorem factor_25 : primeEulerLog 25 abscissa ≤ 408219822/10^10 := by
  have h := factor_upper 25 (2500000794/10^8) (408219822/10^10)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  push_cast at h
  exact h

theorem factor_65536 : primeEulerLog 65536 abscissa ≤ 152598/10^10 := by
  have h := factor_upper 65536 (6553607268169/10^8) (152598/10^10)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  push_cast at h
  exact h

/-- The log of the zeta function with the three indicated norms omitted,
divided by the absolute degree. -/
def omittedLog (E : Type*) [Field E] [NumberField E] : ℝ :=
  Real.log (dedekindZeta E abscissa).re / (Module.finrank ℚ E : ℝ) -
    (normalizedPrimeNormCount E 9 * primeEulerLog 9 abscissa +
     normalizedPrimeNormCount E 25 * primeEulerLog 25 abscissa +
     normalizedPrimeNormCount E 65536 * primeEulerLog 65536 abscissa)

variable (E : Type*) [Field E] [NumberField E] [IsGalois ℚ E]

/-- Absolute ramification and residue degree in the fixed finite layer. -/
def LocalType (p e f : ℕ) : Prop :=
  (rationalPrimeIdeal p).ramificationIdxIn (𝓞 E) = e ∧
  (rationalPrimeIdeal p).inertiaDegIn (𝓞 E) = f

theorem norm_count {p e f : ℕ} (hp : Nat.Prime p) (he : 0 < e)
    (hf : 0 < f) (h : LocalType E p e f) :
    normalizedPrimeNormCount E (p^f) = 1 / ((e:ℝ)*f) := by
  have hd : (0:ℝ) < Module.finrank ℚ E := by
    exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=E)
  rw [normalizedPrimeNormCount, div_eq_div_iff hd.ne' (by positivity), one_mul]
  exact_mod_cast primeNormCount_mul_ramification_residue E p hp e f hf h.1 h.2

theorem zeta_bound_of_omitted
    (h2 : LocalType E 2 256 16) (h3 : LocalType E 3 4 2) (h5 : LocalType E 5 4 2)
    (h : omittedLog E ≤ 4000/100000000) : ZetaBound E := by
  have a := norm_count E (by decide) (by decide) (by decide) h2
  have b := norm_count E (by decide) (by decide) (by decide) h3
  have c := norm_count E (by decide) (by decide) (by decide) h5
  norm_num at a b c
  rw [omittedLog, a, b, c] at h
  have H := normalizedDebit_le_remainder E (by norm_num [abscissa] : 1 < abscissa)
    (by norm_num [abscissa])
  rw [b,c] at H
  have h9 := log_le_of_logHi_le (y := 9) (hi := 21973/10000)
    (by norm_num) (by decide +kernel)
  have h25 := log_le_of_logHi_le (y := 25) (hi := 32189/10000)
    (by norm_num) (by decide +kernel)
  push_cast at h9 h25
  unfold primeDebitWeight at H
  constructor
  · change Real.log (dedekindZeta E abscissa).re / (Module.finrank ℚ E : ℝ) ≤
      (1986580:ℝ)/100000000
    linarith [factor_9, factor_25, factor_65536]
  · linarith [factor_65536]

end UnitDistance.Octic
