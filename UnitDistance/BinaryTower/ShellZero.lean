module

public import UnitDistance.BinaryTower.ShellPrice

@[expose] public section

/-!
# Uniform price of the zero-width shell

After multiplying the cost by q, the mass bound contains a small power of
√q. Its tangent at √q = 2300 suffices up to exponent 1.048060.
Split the logarithm estimate at 1500² and 1800².
-/
namespace UnitDistance.BinaryTower.ShellZero
open UnitDistance.Sqrt241.Numerics
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

private theorem tangent {x e : ℝ} (hx : 0 < x) (he : 0 ≤ e) (he' : e ≤ 1) :
    x ^ e ≤ 1 + e * (x-1) := by
  have ha : 0 < x ^ e := Real.rpow_pos_of_pos hx _
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hx ha)
  have h₂ := Real.log_le_sub_one_of_pos (inv_pos.mpr ha)
  rw [Real.log_div hx.ne' ha.ne', Real.log_rpow hx] at h₁
  rw [Real.log_inv, Real.log_rpow hx] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₁ he
  have h₄ := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr he')
  have hh : 0 ≤ (1 + e * (x-1)) / x ^ e - 1 := by
    simp only [div_eq_mul_inv] at h₃ ⊢
    linarith only [h₃,h₄]
  exact (one_le_div ha).mp (sub_nonneg.mp hh)

private theorem pivot :
    (13225000 : ℝ) ^ (96120/1048060 : ℝ) ≤ 44991/10000 := by
  have h := rpow_le_of_logs (y := 13225000) (e := 96120/1048060)
    (U := 44991/10000) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h
  exact h

private theorem power {q : ℝ} (hq : 0 < q) :
    (q / (2/5)) ^ (96120/1048060 : ℝ) ≤
      44991/10000 * (1 + 2*(96120/1048060)*(Real.sqrt q/2300 - 1)) := by
  have hs := Real.sqrt_pos.mpr hq
  have hx : 0 < Real.sqrt q/2300 := by positivity
  have ht := tangent hx (e := 2*(96120/1048060)) (by norm_num) (by norm_num)
  rw [Real.rpow_mul hx.le, Real.rpow_two] at ht
  have he : q / (2/5) = 13225000 * (Real.sqrt q/2300)^2 := by
    rw [div_pow,Real.sq_sqrt hq.le]
    ring
  rw [he,Real.mul_rpow (by norm_num) (sq_nonneg _)]
  exact mul_le_mul pivot ht (by positivity) (by norm_num)

private theorem split_power {q : ℝ} (hq : 0 < q) :
    ((2/5)/q) ^ (2/(1+48060/1000000) : ℝ) =
      ((2/5)/q)^2 * (q / (2/5)) ^ (96120/1048060 : ℝ) := by
  have hx : 0 < (2/5)/q := by positivity
  rw [show (2/(1+48060/1000000) : ℝ) = 2 + -(96120/1048060) by norm_num,
    Real.rpow_add hx, Real.rpow_two, Real.rpow_neg_eq_inv_rpow, inv_div]

private theorem mass {q : ℝ} (hl : 1690000 ≤ q) :
    q * ((1+48060/1000000) * Real.log
      (1 + 2*(q-1)*((2/5)/q)^(2/(1+48060/1000000):ℝ))) ≤
        12323/10000 + 12035/100000000 * Real.sqrt q := by
  have hq : 0 < q := by linarith
  have hq' : 0 < q-1 := by linarith
  rw [split_power hq]
  have h := Real.log_le_sub_one_of_pos
    (show 0 < 1 + 2*(q-1)*(((2/5)/q)^2 * (q/(2/5))^(96120/1048060:ℝ)) by positivity)
  rw [add_sub_cancel_left] at h
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 1+48060/1000000)) hq.le) ?_
  calc
    _ ≤ q * ((1+48060/1000000) *
        (2*q*(((2/5)/q)^2 * (q/(2/5))^(96120/1048060:ℝ)))) := by
      gcongr
      linarith
    _ = 2*(1+48060/1000000)*(2/5)^2 * (q/(2/5))^(96120/1048060:ℝ) := by
      field_simp
    _ ≤ _ := by linarith only [power hq, Real.sqrt_nonneg q]

private theorem edge {q : ℝ} (hl : 1690000 ≤ q) :
    22399/10000 ≤ q * Real.log (1 + 4*((2/5)/q) + 2*((q-1)+(q-1-1))*((2/5)/q)^2) := by
  have hq : 0 < q := by linarith
  let J := 1 + 4*((2/5)/q) + 2*((q-1)+(q-1-1))*((2/5)/q)^2
  have hp : 0 < J := by
    have ha : 0 < q-1+(q-1-1) := by linarith
    unfold J
    positivity
  have hJ : q*(J-1) = 224/100 - (96/100)/q := by
    unfold J
    field_simp
    ring
  have h₁ : (96/100)/q ≤ 1/100000 := (div_le_iff₀ hq).mpr (by linarith)
  have h₂ : 0 ≤ (96/100)/q := by positivity
  have h₃ : J ≤ 100001/100000 := by
    apply le_of_mul_le_mul_left _ hq
    linarith only [hJ,h₂,hl]
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  change 22399/10000 ≤ q * Real.log J
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (show 1 - J⁻¹ ≤ Real.log J by linarith) hq.le)
  rw [show q * (1 - J⁻¹) = q*(J-1)/J by field_simp]
  apply (le_div_iff₀ hp).mpr
  linarith only [hJ,h₁,h₃]

private theorem cost {q b : ℝ} (hl : 1690000 ≤ q) (hb : 0 ≤ b) (ht : b ≤ Real.log q) :
    q * (1/(q-1) - (Real.log q / (Real.sqrt q-1))/123950) ≤
      10001/10000 - b/123950 * Real.sqrt q := by
  have hq : 0 < q := by linarith
  have hp : 0 < q-1 := by linarith
  have hs : 1 < Real.sqrt q := by
    rw [Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)]
    linarith
  have h₁ : q * (1/(q-1)) ≤ 10001/10000 := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hp).mpr (by linarith)
  have h₂ : b * Real.sqrt q ≤ q * (Real.log q / (Real.sqrt q-1)) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (sub_pos.mpr hs)).mpr
    have hbq : b * (Real.sqrt q)^2 = b*q := by rw [Real.sq_sqrt hq.le]
    linarith only [mul_le_mul_of_nonneg_left ht hq.le,hbq,mul_nonneg hb (Real.sqrt_nonneg q)]
  rw [mul_sub,← mul_div_assoc q (Real.log q / (Real.sqrt q-1))]
  linarith only [h₁,h₂]

private theorem gain_limit {q : ℝ} (hl : 1690000 ≤ q) (hu : q ≤ 49000000) :
    max 0 (1/(q-1) - (Real.log q / (Real.sqrt q-1))/123950) ≤
      Real.log (1 + 4*((2/5)/q) + 2*((q-1)+(q-1-1))*((2/5)/q)^2) -
        (1+48060/1000000)*Real.log (1 + 2*(q-1)*((2/5)/q)^(2/(1+48060/1000000):ℝ)) := by
  have hq : 0 < q := by linarith
  have hs : Real.sqrt q ≤ 7000 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num,by linarith⟩
  refine max_le ?_ ?_
  · apply le_of_mul_le_mul_left _ hq
    linarith only [edge hl,mass hl,hs]
  · apply le_of_mul_le_mul_left _ hq
    rcases le_total q 2250000 with hsmall | hlarge
    · have hlog : 1434/100 ≤ Real.log q := by
        have h := log_ge_of_le_logLo (y := 1690000) (lo := 1434/100)
          (by norm_num) (by decide +kernel)
        push_cast at h
        exact h.trans (Real.log_le_log (by norm_num) hl)
      have hr : Real.sqrt q ≤ 1500 := by
        rw [Real.sqrt_le_iff]
        exact ⟨by norm_num,by linarith⟩
      linarith only [cost hl (by norm_num) hlog,edge hl,mass hl,hr]
    · rcases le_total q 3240000 with hmid | hbig
      · have hlog : 1462/100 ≤ Real.log q := by
          have h := log_ge_of_le_logLo (y := 2250000) (lo := 1462/100)
            (by norm_num) (by decide +kernel)
          push_cast at h
          exact h.trans (Real.log_le_log (by norm_num) hlarge)
        have hr : Real.sqrt q ≤ 1800 := by
          rw [Real.sqrt_le_iff]
          exact ⟨by norm_num,by linarith⟩
        linarith only [cost hl (by norm_num) hlog,edge hl,mass hl,hr]
      · have hlog : 1499/100 ≤ Real.log q := by
          have h := log_ge_of_le_logLo (y := 3240000) (lo := 1499/100)
            (by norm_num) (by decide +kernel)
          push_cast at h
          exact h.trans (Real.log_le_log (by norm_num) hbig)
        linarith only [cost hl (by norm_num) hlog,edge hl,mass hl,Real.sqrt_nonneg q]

theorem gain {q δ : ℝ} (hl : 1690000 ≤ q) (hu : q ≤ 49000000)
    (hδ : 0 ≤ δ) (ht : δ ≤ 48060/1000000) :
    max 0 (1/(q-1) - (Real.log q / (Real.sqrt q-1))/123950) ≤
      Real.log (1 + 4*((2/5)/q) + 2*((q-1)+(q-1-1))*((2/5)/q)^2) -
        (1+δ)*Real.log (1 + 2*(q-1)*((2/5)/q)^(2/(1+δ):ℝ)) := by
  have hq : 0 < q := by linarith
  have hp : 0 ≤ 2*(q-1) := by linarith
  have he : (2 / (1+48060/1000000) : ℝ) ≤ 2 / (1+δ) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have hr : ((2/5)/q)^(2/(1+δ):ℝ) ≤ ((2/5)/q)^(2/(1+48060/1000000):ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hq).mpr (by linarith)) he
  have hn : 0 ≤ 2*(q-1)*((2/5)/q)^(2/(1+δ):ℝ) := mul_nonneg hp (by positivity)
  refine (gain_limit hl hu).trans (sub_le_sub le_rfl ?_)
  refine mul_le_mul ?_ ?_ ?_ ?_
  · linarith
  · exact Real.log_le_log (by linarith) (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr hp))
  · exact Real.log_nonneg (by linarith)
  · norm_num

end
end UnitDistance.BinaryTower.ShellZero
