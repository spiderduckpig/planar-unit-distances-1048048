/-
Copyright (c) 2024 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll, David Loeffler

Adapted from Mathlib.NumberTheory.LSeries.Nonvanishing at the project
revision. The Euler factors here run over prime ideals.
-/
module

public import UnitDistance.Upstream.AINTLIB.ExplicitFormula.ZeroCapture
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.NumberTheory.EulerProduct.ExpLog

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-! # The 3, 4, 1 inequality for the Dedekind zeta function -/

noncomputable section
open NumberField Complex Filter
namespace UnitDistance.MixedTower.Zeta
open scoped Topology

private lemma re_log_comb_nonneg' {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) {z : ℂ} (hz : ‖z‖ = 1) :
      0 ≤ 3 * (-log (1 - a)).re + 4 * (-log (1 - a * z)).re + (-log (1 - a * z ^ 2)).re := by
  have hac₀ : ‖(a : ℂ)‖ < 1 := by
    simp only [Complex.norm_of_nonneg ha₀, ha₁]
  have hac₁ : ‖a * z‖ < 1 := by rwa [norm_mul, hz, mul_one]
  have hac₂ : ‖a * z ^ 2‖ < 1 := by rwa [norm_mul, norm_pow, hz, one_pow, mul_one]
  rw [← ((hasSum_re <| hasSum_taylorSeries_neg_log hac₀).mul_left 3).add
    ((hasSum_re <| hasSum_taylorSeries_neg_log hac₁).mul_left 4) |>.add
    (hasSum_re <| hasSum_taylorSeries_neg_log hac₂) |>.tsum_eq]
  refine tsum_nonneg fun n ↦ ?_
  simp only [← ofReal_pow, div_natCast_re, ofReal_re, mul_pow, mul_re, ofReal_im, zero_mul,
    sub_zero]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · simp only [← mul_div_assoc, ← add_div]
    refine div_nonneg ?_ n.cast_nonneg
    rw [← pow_mul, pow_mul', sq, mul_re, ← sq, ← sq, ← sq_norm_sub_sq_re, norm_pow, hz]
    convert! (show 0 ≤ 2 * a ^ n * ((z ^ n).re + 1) ^ 2 by positivity) using 1
    ring

private theorem local_pos {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 1 < x) (y : ℝ) :
    0 ≤ 3 * (-log (1 - (n:ℂ) ^ (-(x:ℂ)))).re +
          4 * (-log (1 - (n:ℂ) ^ (-(x + I * y)))).re +
          (-log (1 - (n:ℂ) ^ (-(x + 2 * I * y)))).re := by
  have ht : (n : ℝ) ^ (-x) < 1 := by
    rw [Real.rpow_neg (Nat.cast_nonneg n), inv_lt_one_iff₀]
    exact .inr <| Real.one_lt_rpow (mod_cast one_lt_two.trans_le hn) <| zero_lt_one.trans hx
  have hz : ‖(n : ℂ) ^ (-(I * y))‖ = 1 := by
    rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos (mod_cast by omega)]
    simp
  have h := re_log_comb_nonneg' (by positivity) ht hz
  have hne : (n:ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [ofReal_cpow (Nat.cast_nonneg n) (-x), ofReal_natCast, ofReal_neg] at h
  rw [neg_add, neg_add (x:ℂ) (2 * I * y), cpow_add _ _ hne, cpow_add _ _ hne,
    show -(2 * I * y) = (2 : ℕ) * -(I * y) by ring, cpow_nat_mul]
  exact h

variable (K : Type) [Field K] [NumberField K]

abbrev P := {p : Ideal (𝓞 K) // p.IsPrime ∧ p ≠ ⊥}

private theorem norm_ge (p : P K) : 2 ≤ Ideal.absNorm p.1 := by
  have h0 : Ideal.absNorm p.1 ≠ 0 := fun h => p.2.2 (Ideal.absNorm_eq_zero_iff.mp h)
  have h1 : Ideal.absNorm p.1 ≠ 1 := fun h => p.2.1.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  omega

def term (s : ℂ) (p : P K) := -log (1 - (Ideal.absNorm p.1 : ℂ) ^ (-s))

theorem sum_term {s : ℂ} (hs : 1 < s.re) : Summable (term K s) := by
  let f (p : P K) : Chebotarev.NonzeroIdeal K := ⟨p.1,p.2.2⟩
  have hf : Function.Injective f := by
    intro p q h
    exact Subtype.ext (congrArg (fun x : Chebotarev.NonzeroIdeal K => x.1) h)
  have h := (Chebotarev.hasSum_nonzeroIdeal_absNorm_cpow K hs).summable.comp_injective hf
  exact h.clog_one_sub.neg

theorem exp_sum {s : ℂ} (hs : 1 < s.re) :
    exp (∑' p, term K s p) = dedekindZeta K s := by
  rw [Chebotarev.dedekindZeta_eq_tprod_primeIdeal K hs,
    ← (sum_term K hs).hasSum.cexp.tprod_eq]
  refine tprod_congr fun p => ?_
  have hn := norm_ge K p
  have hn1 : (1:ℝ) < Ideal.absNorm p.1 := by
    exact_mod_cast (by omega : 1 < Ideal.absNorm p.1)
  have ht : ‖(Ideal.absNorm p.1:ℂ)^(-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re,
      Real.rpow_neg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hn1 (by linarith))
  have hne : 1 - (Ideal.absNorm p.1:ℂ)^(-s) ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h, norm_one] at ht
    exact lt_irrefl _ ht
  rw [Function.comp_apply,term,exp_neg,exp_log hne]

theorem norm_product {x : ℝ} (hx : 1 < x) (y : ℝ) :
    ‖dedekindZeta K x ^ 3 * dedekindZeta K (x + I * y) ^ 4 *
      dedekindZeta K (x + 2 * I * y)‖ ≥ 1 := by
  have h₀ : 1 < (x:ℂ).re := hx
  have h₁ : 1 < ((x:ℂ) + I * y).re := by simpa using hx
  have h₂ : 1 < ((x:ℂ) + 2 * I * y).re := by simpa using hx
  have H₀ := sum_term K h₀
  have H₁ := sum_term K h₁
  have H₂ := sum_term K h₂
  have hsum₀ := (hasSum_re H₀.hasSum).summable.mul_left 3
  have hsum₁ := (hasSum_re H₁.hasSum).summable.mul_left 4
  have hsum₂ := (hasSum_re H₂.hasSum).summable
  rw [← exp_sum K h₀, ← exp_sum K h₁, ← exp_sum K h₂]
  simp only [← exp_nat_mul, Nat.cast_ofNat, ← exp_add, norm_exp, add_re, mul_re,
    re_ofNat, im_ofNat, zero_mul, sub_zero, Real.one_le_exp_iff]
  rw [re_tsum H₀, re_tsum H₁, re_tsum H₂, ← tsum_mul_left, ← tsum_mul_left,
    ← hsum₀.tsum_add hsum₁, ← (hsum₀.add hsum₁).tsum_add hsum₂]
  exact tsum_nonneg fun p => local_pos (norm_ge K p) hx y

end UnitDistance.MixedTower.Zeta
