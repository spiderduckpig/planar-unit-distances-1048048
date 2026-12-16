module

public import UnitDistance.TsfasmanVladutWeil
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

/-!
# Gaussian tests in the explicit formula

The parameter goes to zero after the field degrees go to infinity.
Every exponential tilt of the test is bounded, integrable and Lipschitz.
-/

noncomputable section
namespace UnitDistance.Octic.Critical
open NumberFieldAnalysis MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

def kernel (e x : ℝ) : ℂ := Real.exp (-e*x^2)
def tilt (e c x : ℝ) : ℂ := kernel e x * Real.exp (c*x)
def top (e c : ℝ) := Real.exp (c^2/(2*e))

theorem tilt_eq (e c x : ℝ) : tilt e c x = (Real.exp (-e*x^2+c*x) : ℝ) := by
  simp only [tilt,kernel,Real.exp_add,Complex.ofReal_mul]

theorem tilt_bound {e : ℝ} (he : 0 < e) (c x : ℝ) :
    ‖tilt e c x‖ ≤ top e c * Real.exp (-(e/2)*x^2) := by
  rw [tilt_eq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    top,← Real.exp_add,Real.exp_le_exp]
  field_simp
  nlinarith [sq_nonneg (e*x-c)]

theorem tilt_le {e : ℝ} (he : 0 < e) (c x : ℝ) :
    ‖tilt e c x‖ ≤ top e c := by
  refine (tilt_bound he c x).trans (mul_le_of_le_one_right (Real.exp_pos _).le ?_)
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))

theorem tilt_integrable {e : ℝ} (he : 0 < e) (c : ℝ) : Integrable (tilt e c) := by
  refine ((integrable_exp_neg_mul_sq (half_pos he)).const_mul (top e c)).mono' ?_
    (.of_forall (tilt_bound he c))
  exact (show Continuous (tilt e c) by unfold tilt kernel; fun_prop).aestronglyMeasurable

def lip (e c : ℝ) : ℝ≥0 :=
  ⟨(|c|+|e|+2) * top e c, by unfold top; positivity⟩

theorem tilt_lipschitz {e : ℝ} (he : 0 < e) (c : ℝ) :
    LipschitzWith (lip e c) (tilt e c) := by
  have hd (x : ℝ) : HasDerivAt (tilt e c) (tilt e c x * ((c-2*e*x : ℝ) : ℂ)) x := by
    simp_rw [funext (tilt_eq e c)]
    have h : HasDerivAt (fun t : ℝ => -e*t^2+c*t) (c-2*e*x) x := by
      convert (((hasDerivAt_id' x).pow 2).const_mul (-e)).add
        ((hasDerivAt_id' x).const_mul c) using 1
      push_cast
      ring
    simpa only [Complex.ofReal_mul] using h.exp.ofReal_comp
  apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hd x).differentiableAt)
  intro x
  change ‖deriv (tilt e c) x‖ ≤ (|c|+|e|+2) * top e c
  rw [(hd x).deriv,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he]
  have hlin : |c-2*e*x| ≤ (|c|+e+2)*Real.exp (e/2*x^2) := by
    refine (abs_sub _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp _) (by positivity)))
    rw [abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)*e)]
    have ht : 2*e*|x| ≤ e + e*x^2 := by
      have h := mul_nonneg he.le (sq_nonneg (|x|-1))
      nlinarith [sq_abs x,congrArg (fun t => e*t) (sq_abs x)]
    nlinarith [mul_nonneg (add_nonneg (abs_nonneg c) he.le) (mul_nonneg he.le (sq_nonneg x))]
  refine (mul_le_mul (tilt_bound he c x) hlin (abs_nonneg _) (by unfold top; positivity)).trans
    (le_of_eq ?_)
  rw [neg_mul,Real.exp_neg]
  field_simp

@[simp] theorem kernel_zero (e : ℝ) : kernel e 0 = 1 := by simp [kernel]
@[simp] theorem kernel_neg (e x : ℝ) : kernel e (-x) = kernel e x := by simp [kernel]
@[simp] theorem tilt_zero (e : ℝ) : tilt e 0 = kernel e := by ext; simp [tilt]

theorem kernel_bound {e : ℝ} (he : 0 < e) (x : ℝ) : ‖kernel e x‖ ≤ 1 := by
  simpa [top] using tilt_le he 0 x

theorem kernel_lipschitz {e : ℝ} (he : 0 < e) :
    LipschitzWith (lip e 0) (kernel e) := by simpa using tilt_lipschitz he 0

theorem kernel_integrable {e : ℝ} (he : 0 < e) : Integrable (kernel e) := by
  simpa using tilt_integrable he 0

theorem kernel_div {e : ℝ} (he : 0 < e) :
    IntegrableOn (fun x : ℝ => (kernel e 0 - kernel e x)/(x:ℂ)) (Ioc (-1) 1) :=
  integrableOn_originDiffQuot_window (kernel_lipschitz he) (kernel_bound he)

theorem kernel_lp {e : ℝ} (he : 0 < e) :
    MemLp (fun x : ℝ => (kernel e 0 - kernel e x)/(x:ℂ)) 2 (volume : Measure ℝ) :=
  memLp_two_originDiffQuot (kernel_lipschitz he) (kernel_bound he)

end UnitDistance.Octic.Critical
