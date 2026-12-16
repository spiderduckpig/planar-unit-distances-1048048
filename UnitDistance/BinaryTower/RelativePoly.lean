-- Adapted from UnitDistance.MixedTower.Geometry.StudentComplexPolynomial (see lean/NOTICE).
module

public import UnitDistance.BinaryTower.RelativeTube
public import UnitDistance.StudentComplexPolynomial

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2500000
open UnitDistance.BernsteinTube Finset
namespace UnitDistance.BinaryTower.ProfileSix.Witness

noncomputable def complexBernsteinCoefficients (i j : ℕ) : ℂ := bernsteinCoefficientNat i j

noncomputable def complexPolynomial (t u : ℂ) : ℂ :=
  BernsteinTube.patch complexBernsteinCoefficients t u

theorem complexPolynomial_ofReal (t u : ℝ) : complexPolynomial (t:ℂ) (u:ℂ) =
    ((polynomial t u : ℝ) : ℂ) := by
  unfold complexPolynomial BernsteinTube.patch polynomial
  simp_rw [← Fin.sum_univ_eq_sum_range]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  simp [complexBernsteinCoefficients, bernsteinCoefficientNat, i.isLt, j.isLt,
    BernsteinTube.basis, bernstein3]

private theorem difference_complex (r s i j : ℕ) :
    BernsteinTube.difference complexBernsteinCoefficients r s i j =
      ((BernsteinTube.difference bernsteinCoefficientNat r s i j : ℚ) : ℂ) := by
  simp [BernsteinTube.difference, complexBernsteinCoefficients]

theorem change_norm {x y : ℂ} (hx : ‖x‖ ≤ (fourierTubeOmega : ℝ))
    (hy : ‖y‖ ≤ (fourierTubeOmega : ℝ)) (i j : Fin 4) :
    ‖changeAt complexBernsteinCoefficients x y i j‖ ≤
    (fourierTubeLoss : ℝ)*(bernsteinCoefficients i j : ℝ) := by
  have hcert := (Rat.cast_le (K := ℝ)).mpr (relative_certificate i j)
  simp only [Rat.cast_mul,bernsteinCoefficientNat,i.isLt,j.isLt,↓reduceDIte] at hcert
  apply le_trans _ hcert
  unfold changeAt relativeBound
  simp only [Rat.cast_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro r hr
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro s hs
  split_ifs
  · simp
  · simp only [norm_mul,norm_pow,Complex.norm_natCast,difference_complex,Complex.norm_ratCast,
      Rat.cast_mul,Rat.cast_natCast,Rat.cast_pow,Rat.cast_abs]
    have ho : (0:ℝ) ≤ fourierTubeOmega := by norm_num [fourierTubeOmega]
    gcongr <;> positivity

theorem relative_factor {t : ℝ} (ht : 0 ≤ t) (h : ℂ)
    (hh : ‖h‖ ≤ (fourierTubeOmega : ℝ)*t) :
    ∃ x : ℂ, h = (t : ℂ) * x ∧ ‖x‖ ≤ (fourierTubeOmega : ℝ) := by
  obtain rfl | hp := ht.eq_or_lt
  · rw [mul_zero] at hh
    have hh := norm_eq_zero.mp (le_antisymm hh (norm_nonneg h))
    exact ⟨0,by simp [hh],by norm_num [fourierTubeOmega]⟩
  refine ⟨h/t,(mul_div_cancel₀ _ (by exact_mod_cast hp.ne' : (t:ℂ) ≠ 0)).symm,?_⟩
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  exact (div_le_iff₀ hp).mpr hh

theorem norm_basis {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (i : Fin 4) :
    ‖basis 3 i (t:ℂ)‖ = bernstein3 i t := by
  have he : basis 3 i (t:ℂ) = ((basis 3 i t:ℝ):ℂ) := by simp [basis]
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (basis_nonneg ht ht')]
  rfl

theorem complexPolynomial_perturbation {t u : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (h k : ℂ) (hh : ‖h‖ ≤ (fourierTubeOmega : ℝ)*t) (hk : ‖k‖ ≤ (fourierTubeOmega : ℝ)*u) :
    ‖complexPolynomial ((t:ℂ)+h) ((u:ℂ)+k) - (polynomial t u : ℂ)‖ ≤
      (fourierTubeLoss : ℝ) * polynomial t u := by
  obtain ⟨x,rfl,hx⟩ := relative_factor ht0 h hh
  obtain ⟨y,rfl,hy⟩ := relative_factor hu0 k hk
  rw [← complexPolynomial_ofReal,complexPolynomial,complexPolynomial,relative_identity]
  unfold patch polynomial
  simp_rw [← Fin.sum_univ_eq_sum_range]
  rw [mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j _
  rw [norm_mul,norm_mul,norm_basis ht0 ht1,norm_basis hu0 hu1,
    ← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (change_norm hx hy i j) (basis_nonneg ht0 ht1))
    (basis_nonneg hu0 hu1)

/-- The actual complex polynomial stays strictly in the right half-plane,
providing the nonvanishing needed for a holomorphic fractional power. -/
theorem complexPolynomial_re_pos {t u : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (h k : ℂ) (hh : ‖h‖ ≤ (Witness.fourierTubeOmega : ℝ)*t) (hk : ‖k‖ ≤ (Witness.fourierTubeOmega : ℝ)*u) :
    0 < (complexPolynomial ((t:ℂ)+h) ((u:ℂ)+k)).re := by
  have hP := (polynomial_bounds ht0 ht1 hu0 hu1).1
  have hdiff := complexPolynomial_perturbation ht0 ht1 hu0 hu1 h k hh hk
  have hq : (fourierTubeLoss : ℝ) < 3/5 := by
    have h := (Rat.cast_lt (K:=ℝ)).mpr fourierTubeLoss_lt
    norm_num at h ⊢
    exact h
  have hre := (abs_le.mp (Complex.abs_re_le_norm
    (complexPolynomial ((t:ℂ)+h) ((u:ℂ)+k) - (polynomial t u : ℂ)))).1
  simp only [Complex.sub_re, Complex.ofReal_re] at hre
  nlinarith

/-- The same certified tube gives the relative upper bound used before
taking the actual p-th power in the Fourier majorant. -/
theorem complexPolynomial_norm_le {t u : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (h k : ℂ) (hh : ‖h‖ ≤ (Witness.fourierTubeOmega : ℝ)*t) (hk : ‖k‖ ≤ (Witness.fourierTubeOmega : ℝ)*u) :
    ‖complexPolynomial ((t:ℂ)+h) ((u:ℂ)+k)‖ ≤
      (1+(fourierTubeLoss : ℝ))*polynomial t u := by
  have hP := (polynomial_bounds ht0 ht1 hu0 hu1).1
  have hdiff := complexPolynomial_perturbation ht0 ht1 hu0 hu1 h k hh hk
  have hq : (0:ℝ) ≤ (fourierTubeLoss : ℝ) := by exact_mod_cast fourierTubeLoss_nonneg
  have htri : ‖complexPolynomial ((t:ℂ)+h) ((u:ℂ)+k)‖ ≤
      ‖complexPolynomial ((t:ℂ)+h) ((u:ℂ)+k) - (polynomial t u : ℂ)‖ + polynomial t u := by
    simpa only [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (show 0 < polynomial t u by linarith)] using
      norm_add_le (complexPolynomial ((t:ℂ)+h) ((u:ℂ)+k) - (polynomial t u : ℂ)) (polynomial t u : ℂ)
  nlinarith [mul_le_mul_of_nonneg_left hP hq]

end UnitDistance.BinaryTower.ProfileSix.Witness
