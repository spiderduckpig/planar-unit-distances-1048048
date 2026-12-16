module

public import UnitDistance.Octic.Critical.Gaussian

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-!
# The transform of the Gaussian and its decay

On the critical line this test has positive real transform. In the
enlarged strip it has uniform quadratic decay, which is enough for
each of the contour and gamma terms of the explicit formula.
-/

noncomputable section
namespace UnitDistance.Octic.Critical
open NumberFieldAnalysis MeasureTheory Set Filter Complex
open scoped Topology

def mass (e : ℝ) := (Real.pi / e) ^ ((1:ℝ)/2)

theorem mass_pos {e : ℝ} (he : 0 < e) : 0 < mass e := by unfold mass; positivity

theorem formula {e : ℝ} (he : 0 < e) (s : ℂ) :
    DedekindResidue.paperPhi (kernel e) s =
      (mass e : ℂ) * Complex.exp ((s-1/2)^2/(4*(e:ℂ))) := by
  have hi (x : ℝ) : kernel e x * Complex.exp ((s-1/2)*x) =
      Complex.exp ((-(e:ℂ))*x^2 + (s-1/2)*x + 0) := by
    simp [kernel,Complex.ofReal_exp,Complex.exp_add]
  unfold DedekindResidue.paperPhi
  simp_rw [hi]
  rw [integral_cexp_quadratic (by simpa using he : (-(e:ℂ)).re < 0)]
  unfold mass
  rw [Complex.ofReal_cpow (by positivity)]
  push_cast
  rw [neg_neg,mul_neg,div_neg,sub_neg_eq_add,zero_add]

theorem differentiable {e : ℝ} (he : 0 < e) :
    Differentiable ℂ (DedekindResidue.paperPhi (kernel e)) := by
  rw [funext (formula he)]
  fun_prop

theorem re_positive {e : ℝ} (he : 0 < e) {s : ℂ} (hs : s.re = 1/2) :
    0 ≤ (DedekindResidue.paperPhi (kernel e) s).re := by
  have hm : s-1/2 = (s.im:ℂ)*I := by apply Complex.ext <;> simp [hs]
  rw [formula he,hm,mul_pow,I_sq,mul_neg_one,← Complex.ofReal_pow]
  rw [show -((s.im^2:ℝ):ℂ)/(4*(e:ℂ)) = ((-(s.im^2)/(4*e):ℝ):ℂ) by push_cast; rfl,
    ← Complex.ofReal_exp,← Complex.ofReal_mul,Complex.ofReal_re]
  exact (mul_pos (mass_pos he) (Real.exp_pos _)).le

def decay (e : ℝ) : ℝ := mass e * Real.exp (1/(4*e)) * (1+4*e)

theorem decay_pos {e : ℝ} (he : 0 < e) : 0 < decay e := by
  unfold decay
  have := mass_pos he
  positivity

theorem strip {e : ℝ} (he : 0 < e) (σ t : ℝ) (h0 : -1/4 ≤ σ) (h1 : σ ≤ 1+1/4) :
    ‖DedekindResidue.paperPhi (kernel e) ((σ:ℂ)+(t:ℂ)*I)‖ ≤ decay e/(max |t| 1)^2 := by
  have hpos : 0 < max |t| 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hr : ((((σ:ℂ)+(t:ℂ)*I-1/2)^2)/(4*(e:ℂ))).re =
      (σ-1/2)^2/(4*e) - t^2/(4*e) := by
    rw [show (4:ℂ)*(e:ℂ) = ((4*e:ℝ):ℂ) by push_cast; rfl,Complex.div_ofReal_re]
    simp [sq,Complex.mul_re,Complex.mul_im,sub_div]
  have ha : (σ-1/2)^2 ≤ 1 := by nlinarith
  have hb : (max |t| 1)^2 ≤ (1+4*e)*Real.exp (t^2/(4*e)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
    have h : (max |t| 1)^2 ≤ t^2+1 := by
      rcases le_total |t| 1 with hat|hat
      · rw [max_eq_right hat]; nlinarith
      · rw [max_eq_left hat,sq_abs]; linarith
    apply h.trans
    field_simp
    nlinarith [sq_nonneg t]
  rw [formula he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mass_pos he),
    Complex.norm_exp,hr,Real.exp_sub,← mul_div_assoc,decay,div_le_div_iff₀
      (Real.exp_pos _) (by positivity)]
  have hc := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ha (by positivity : 0 ≤ 4*e)))
    (mass_pos he).le
  refine (mul_le_mul hc hb (sq_nonneg _) (mul_nonneg (mass_pos he).le (Real.exp_pos _).le)).trans
    (le_of_eq ?_)
  ring

theorem fourier {e : ℝ} (he : 0 < e) (t : ℝ) (ht : 1 ≤ |t|) :
    ‖∫ x : ℝ, kernel e x*Complex.exp (((t*x:ℝ):ℂ)*I)‖ ≤ decay e/t^2 := by
  have hu : (∫ x : ℝ, kernel e x*Complex.exp (((t*x:ℝ):ℂ)*I)) =
      DedekindResidue.paperPhi (kernel e) ((1/2:ℂ)+(t:ℂ)*I) := by
    apply integral_congr_ae
    filter_upwards [] with x
    congr 2
    push_cast
    ring
  rw [hu]
  have h := strip he (1/2) t (by norm_num) (by norm_num)
  rw [max_eq_left ht,sq_abs] at h
  push_cast at h
  exact h

theorem half_fourier {e : ℝ} (he : 0 < e) (t : ℝ) (ht : 1 ≤ |t|) :
    ‖∫ x : ℝ, (kernel e (x/2)/2)*Complex.exp (((t*x:ℝ):ℂ)*I)‖ ≤ (decay e/4)/t^2 := by
  rw [tv_half_scaled_fourier]
  have ht' : 1 ≤ |2*t| := by rw [abs_mul]; norm_num; linarith
  convert fourier he (2*t) ht' using 1
  ring

end UnitDistance.Octic.Critical
