module

public import UnitDistance.HeckePairedProduct
public import UnitDistance.HeckeEntireMonotonicity

@[expose] public section

/-!
# Bounding a short logarithmic increment by a longer one

For a completed zeta factor with zeros on the critical line, pairing
opposite ordinates gives the real factor (t²+y²)/y². The estimates below
are uniform in the ordinates. They also handle zeros at the center.
-/
namespace UnitDistance.BinaryTower.Increment
open UnitDistance.HeckeAnalysis Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

def Good (f : ℝ → ℝ) (ε : ℝ) : Prop :=
  0 < f (1/2) ∧ 0 < f (1/2+ε) ∧ 0 < f (3/2) ∧
  Real.log (f (1/2+ε)) - Real.log (f (1/2)) ≤
    12*ε*(Real.log (f (3/2)) - Real.log (f (1/2+ε)))

variable {ε : ℝ}

theorem Good.mul {f g : ℝ → ℝ} (h : Good f ε) (k : Good g ε) :
    Good (fun t => f t * g t) ε := by
  obtain ⟨a,b,c,h⟩ := h
  obtain ⟨x,y,z,k⟩ := k
  refine ⟨mul_pos a x,mul_pos b y,mul_pos c z,?_⟩
  rw [Real.log_mul b.ne' y.ne',Real.log_mul a.ne' x.ne',Real.log_mul c.ne' z.ne']
  linarith

theorem good_const {x : ℝ} (h : 0 < x) : Good (fun _ => x) ε :=
  ⟨h,h,h,by simp⟩

theorem good_sq (hε : 0 < ε) (he : ε ≤ 1/4) {y : ℝ} (hy : 0 ≤ y) :
    Good (fun t => t^2+y) ε := by
  let a : ℝ := (1/2:ℝ)^2+y
  let b := (1/2+ε)^2+y
  let c := (3/2:ℝ)^2+y
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hc : 0 < c := by unfold c; positivity
  refine ⟨ha,hb,hc,?_⟩
  have hl := Real.log_le_sub_one_of_pos (div_pos hb ha)
  have hr := Real.log_le_sub_one_of_pos (div_pos hb hc)
  rw [Real.log_div hb.ne' ha.ne'] at hl
  rw [Real.log_div hb.ne' hc.ne'] at hr
  have hi : b/a-1 ≤ (3/2*ε)/a := by
    rw [div_sub_one ha.ne',div_le_div_iff_of_pos_right ha]
    unfold b a
    nlinarith
  have hj : (3/2:ℝ)/c ≤ 1-b/c := by
    rw [one_sub_div hc.ne',div_le_div_iff_of_pos_right hc]
    unfold c b
    nlinarith
  have hk : (3/2*ε)/a ≤ 12*ε*((3/2)/c) := by
    rw [← mul_div_assoc,div_le_div_iff₀ ha hc]
    have ht : c ≤ 12*a := by unfold c a; linarith
    nlinarith [mul_le_mul_of_nonneg_left ht hε.le]
  exact (hl.trans hi).trans (hk.trans (mul_le_mul_of_nonneg_left
    (hj.trans (show 1-b/c ≤ Real.log c - Real.log b by linarith)) (by positivity)))

theorem good_power (hε : 0 < ε) (he : ε ≤ 1/4) (m : ℕ) :
    Good (fun t => t^m) ε := by
  have hh := (good_sq hε he (y:=0) le_rfl).2.2.2
  simp only [add_zero,Real.log_pow] at hh
  refine ⟨by positivity,by positivity,by positivity,?_⟩
  simp only [Real.log_pow]
  push_cast at hh
  linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) m)]

theorem paired_eq {z : ℂ} (hz : z.re = 0) (t : ℝ) :
    pairedFactor z t = (t^2+z.im^2) / z.im^2 := by
  have h₁ : (t:ℂ)^2-z^2 = ((t^2+z.im^2:ℝ) : ℂ) := by
    apply Complex.ext <;> simp [pow_two,Complex.mul_re,Complex.mul_im,hz]
  have h₂ : ‖z^2‖ = z.im^2 := by
    rw [norm_pow,Complex.sq_norm,Complex.normSq_apply,hz]
    ring
  rw [pairedFactor,h₁,h₂,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]

theorem good_factor (hε : 0 < ε) (he : ε ≤ 1/4) {z : ℂ} (hz : z.re = 0) (hn : z ≠ 0) :
    Good (pairedFactor z) ε := by
  have hi : z.im ≠ 0 := by
    intro h
    exact hn (Complex.ext hz h)
  rw [show pairedFactor z = fun t => (t^2+z.im^2)*(z.im^2)⁻¹ by
    funext t; rw [paired_eq hz,div_eq_mul_inv]]
  exact (good_sq hε he (sq_nonneg z.im)).mul (good_const (by positivity))

theorem good_product (hε : 0 < ε) (he : ε ≤ 1/4) {ι : Type*}
    (z : ι → ℂ) (m : ℕ) {A : ℝ} (hA : 0 < A) (hz : ∀ i, (z i).re = 0)
    (hn : ∀ i, z i ≠ 0) (J : Finset ι) :
    Good (pairedPartialProduct z m A J) ε := by
  classical
  refine ((good_const hA).mul (good_power hε he m)).mul (g:=fun t => ∏ i ∈ J, pairedFactor (z i) t) ?_
  induction J using Finset.induction_on with
  | empty => simpa using (good_const (ε:=ε) zero_lt_one)
  | insert i J hi ih =>
    simpa only [Finset.prod_insert hi] using (good_factor hε he (hz i) (hn i)).mul ih

end
end UnitDistance.BinaryTower.Increment
