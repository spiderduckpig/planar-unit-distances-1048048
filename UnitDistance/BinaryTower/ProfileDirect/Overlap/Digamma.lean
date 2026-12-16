-- Specialized from UnitDistance.MixedTower.Overlap.Digamma (see lean/NOTICE).
module

public import UnitDistance.PairOverlapLeadingCollection

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

namespace UnitDistance.BinaryTower.ProfileDirect.Witness.Digamma

open MeasureTheory Set

/-- Subtracting the value at 1 keeps the constants in the leading
overlap calculation rational up to small certified intervals. -/
def center (x : ℝ) := (Complex.digamma (x : ℂ)).re + Real.eulerMascheroniConstant

theorem center_one : center 1 = 0 := by simp [center,Complex.digamma_one]

theorem center_succ {x : ℝ} (hx : 0 < x) : center (x+1) = center x + 1/x := by
  have h := digamma_re_add_nat hx 1
  simp at h
  simp [center,h]
  ring

theorem center_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : center x ≤ center y := by
  have hy : 0 < (y : ℂ).re := hx.trans_le h
  have hI := DedekindResidue.integrableOn_digamma_diff_kernel hx hy
  have he := DedekindResidue.digamma_sub_digamma_eq_integral hx hy
  unfold center
  apply add_le_add_left
  rw [← sub_nonneg,← Complex.sub_re,he]
  refine le_of_le_of_eq ?_ (integral_re hI)
  apply setIntegral_nonneg measurableSet_Ioi
  intro u hu
  have hu' : 0 < u := hu
  have hv : 0 ≤ (Real.exp (-x*u) - Real.exp (-y*u)) / (1 - Real.exp (-u)) := by
    apply div_nonneg
    · exact sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) hu'.le))
    · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu'.le))
  have hh := show 0 ≤ (((Real.exp (-x*u) - Real.exp (-y*u)) /
      (1 - Real.exp (-u)) : ℝ) : ℂ).re from hv
  push_cast at hh
  exact hh

def diff (d x : ℝ) := center (x+d) - center x

section
variable {R : Type*} [Field R]

/-- The successive factors of the inverse factorial expansion. -/
def term (d x : R) : ℕ → R
  | 0 => d / x
  | k+1 => term d x k * ((k:R)+1-d) / (x+k+1)

def series (d x : R) : ℕ → R
  | 0 => 0
  | k+1 => series d x k + term d x k / (k+1)

end

variable {d x : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (hx : 1 ≤ x)

include hx hd hd1 in
theorem basic_bounds : 0 ≤ diff d x ∧ diff d x ≤ 1/x := by
  have hx0 : 0 < x := by linarith
  unfold diff
  have h₁ := center_mono hx0 (show x ≤ x + d by linarith)
  have h₂ := center_mono (show 0 < x + d by linarith) (show x + d ≤ x+1 by linarith)
  rw [center_succ hx0] at h₂
  constructor <;> linarith

include hx hd hd1 in
theorem term_bounds (k : ℕ) : 0 ≤ term d x k ∧ term d x k ≤ 1/x := by
  have hx0 : 0 < x := by linarith
  induction k with
  | zero => exact ⟨div_nonneg hd hx0.le,div_le_div_of_nonneg_right hd1 hx0.le⟩
  | succ k ih =>
    rw [term]
    have hk : 0 ≤ (k:ℝ)+1-d := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hv : 0 < x+k+1 := by positivity
    refine ⟨div_nonneg (mul_nonneg ih.1 hk) hv.le,le_trans ?_ ih.2⟩
    rw [div_le_iff₀ hv]
    exact mul_le_mul_of_nonneg_left (by linarith) ih.1

include hx hd hd1 in
theorem series_bounds (k : ℕ) : 0 ≤ series d x k ∧ series d x k ≤ k/x := by
  induction k with
  | zero => simp [series]
  | succ k ih =>
    rw [series,Nat.cast_succ,add_div]
    have h := term_bounds hd hd1 hx k
    have hk : 1 ≤ (k:ℝ)+1 := by simp
    exact ⟨add_nonneg ih.1 (div_nonneg h.1 (by positivity)),
      add_le_add ih.2 ((div_le_self h.1 hk).trans h.2)⟩

include hx in
theorem term_shift (d : ℝ) (k : ℕ) :
    term d (x+1) k = term d x k * x / (x+k+1) := by
  have hx0 : 0 < x := by linarith
  induction k with
  | zero => simp [term,hx0.ne']
  | succ k ih =>
    rw [term,term,ih,Nat.cast_succ]
    field_simp
    ring

include hx hd in
theorem difference (k : ℕ) :
    (diff d x - series d x k) - (diff d (x+1) - series d (x+1) k) =
      term d x k / (x+d) := by
  have hx0 : 0 < x := by linarith
  induction k with
  | zero =>
    simp only [diff,series,term,sub_zero]
    rw [show x+1+d = x+d+1 by ring,center_succ hx0,center_succ (by positivity : 0 < x+d)]
    field_simp
    ring
  | succ k ih =>
    rw [series,series,term,term_shift hx d k]
    have e : diff d x - series d x k =
        term d x k / (x+d) + (diff d (x+1) - series d (x+1) k) := (sub_eq_iff_eq_add.mp ih)
    rw [← sub_sub,← sub_sub (diff d (x+1)),e]
    field_simp
    ring

private theorem nonneg_of_step (f : ℝ → ℝ) (M : ℝ) (hx : 2 ≤ x)
    (step : ∀ y, 2 ≤ y → f (y+1) ≤ f y)
    (lower : ∀ y, 2 ≤ y → -(M/y) ≤ f y) :
    0 ≤ f x := by
  by_contra! hn
  obtain ⟨n,hn'⟩ := exists_nat_gt (M / (-f x))
  have hstep : ∀ n : ℕ, f (x+n) ≤ f x := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,← add_assoc]
      exact (step _ (by linarith [Nat.cast_nonneg (α := ℝ) k])).trans ih
  have he := (lower (x+n) (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans (hstep n)
  have hp : 0 < -f x := by linarith
  have hpos : 0 < x + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hg : M / (-f x) < x + n := by linarith
  rw [div_lt_iff₀ hp] at hg
  rw [neg_le,le_div_iff₀ hpos] at he
  nlinarith

include hd hd1 in
theorem bounds (k : ℕ) (hk : 0 < k) (hx : 2 ≤ x) :
    series d x k ≤ diff d x ∧ diff d x ≤ series d x k + term d x k := by
  have hlo (y : ℝ) (hy : 2 ≤ y) : 1 ≤ y := by linarith
  constructor
  · rw [← sub_nonneg]
    apply nonneg_of_step (fun y => diff d y - series d y k) k hx
    · intro y hy
      rw [← sub_nonneg,difference hd (hlo _ hy)]
      exact div_nonneg (term_bounds hd hd1 (hlo _ hy) _).1 (by linarith)
    · intro y hy
      linarith [(basic_bounds hd hd1 (hlo _ hy)).1,(series_bounds hd hd1 (hlo _ hy) k).2]
  · rw [← sub_nonneg]
    apply nonneg_of_step (fun y => series d y k + term d y k - diff d y) 1 hx
    · intro y hy
      have hy' := hlo _ hy
      have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
      have hden : y+k+1 ≤ (k+1)*(y+d) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr hy)]
      have hv : 0 < y := by linarith
      have he : term d y k / (y+d) ≤ term d y k - term d (y+1) k := by
        rw [term_shift hy']
        have hmul := mul_le_mul_of_nonneg_left hden (term_bounds hd hd1 hy' k).1
        field_simp
        linarith
      linarith [difference hd hy' k]
    · intro y hy
      linarith [(basic_bounds hd hd1 (hlo _ hy)).2,(term_bounds hd hd1 (hlo _ hy) k).1,
        (series_bounds hd hd1 (hlo _ hy) k).1]

end UnitDistance.BinaryTower.ProfileDirect.Witness.Digamma
