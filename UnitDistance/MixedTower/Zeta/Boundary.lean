module

public import UnitDistance.MixedTower.Zeta.Euler

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-!
# Exclusion of boundary zeros

Let g be an entire continuation of (s−1)ζ(s). A putative zero at
1+iy, y ≠ 0 would make the fourth power of its difference quotient
bounded as the real increment x tends to zero. After clearing factors
the Euler inequality has a positive left limit and right limit zero.
-/

noncomputable section
open NumberField Complex Filter Topology
namespace UnitDistance.MixedTower.Zeta

variable (K : Type) [Field K] [NumberField K]

theorem boundary {g : ℂ → ℂ} (hd : Differentiable ℂ g)
    (hg : ∀ s : ℂ, 1 < s.re → g s = (s-1)*dedekindZeta K s)
    {y : ℝ} (hy : y ≠ 0) : g (1 + I*y) ≠ 0 := by
  intro hzero
  let z : ℂ := 1 + I*y
  let w : ℂ := 1 + 2*I*y
  have h0 : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.continuousWithinAt
      (x := (0:ℝ)) (s := Set.Ioi 0)).tendsto
  have hp : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨h0, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact ofReal_ne_zero.mpr (ne_of_gt (show 0 < x from hx))
  have hz : g z = 0 := hzero
  have ht : Tendsto (fun x : ℝ => (x:ℂ)⁻¹ * g (z+x)) (𝓝[>] 0) (𝓝 (deriv g z)) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp (hd z).hasDerivAt).comp hp
    simpa only [Function.comp_def, hz, sub_zero, smul_eq_mul] using h
  have hlim (v : ℂ) : Tendsto (fun x : ℝ => g (v+x)) (𝓝[>] 0) (𝓝 (g v)) := by
    exact (hd.continuous.tendsto v).comp (by simpa using h0.const_add v)
  have hl : Tendsto (fun x : ℝ => ‖(z+x-1)^4 * (w+x-1)‖) (𝓝[>] 0)
      (𝓝 ‖(z-1)^4*(w-1)‖) := by
    simpa only [add_zero] using
      ((((h0.const_add z).sub_const 1).pow 4).mul ((h0.const_add w).sub_const 1)).norm
  have hr : Tendsto (fun x : ℝ => ‖(x:ℂ) * (g (1+x))^3 * ((x:ℂ)⁻¹ * g (z+x))^4 * g (w+x)‖)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul,norm_zero] using
      (((h0.mul ((hlim 1).pow 3)).mul (ht.pow 4)).mul (hlim w)).norm
  have hle : ‖(z-1)^4*(w-1)‖ ≤ 0 := by
    apply le_of_tendsto_of_tendsto hl hr
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < x := hx
    have hx0 : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr hx'.ne'
    have h1 : 1 < (1 + (x:ℂ)).re := by simp [hx']
    have h2 : 1 < (z + x).re := by simp [z,hx']
    have h3 : 1 < (w + x).re := by simp [w,hx']
    have h := norm_product K (by linarith : 1 < 1+x) y
    rw [Complex.ofReal_add,Complex.ofReal_one, add_right_comm (1:ℂ) (x:ℂ) (I*y),
      add_right_comm (1:ℂ) (x:ℂ) (2*I*y)] at h
    change 1 ≤ ‖dedekindZeta K (1+x)^3 * dedekindZeta K (z+x)^4 *
      dedekindZeta K (w+x)‖ at h
    rw [hg _ h1,hg _ h2,hg _ h3,add_sub_cancel_left]
    have heq : (x:ℂ) * ((x:ℂ)*dedekindZeta K (1+x))^3 *
        ((x:ℂ)⁻¹ * ((z+x-1)*dedekindZeta K (z+x)))^4 * ((w+x-1)*dedekindZeta K (w+x)) =
        (z+x-1)^4 * (w+x-1) *
          (dedekindZeta K (1+x)^3 * dedekindZeta K (z+x)^4 * dedekindZeta K (w+x)) := by
      field_simp
    rw [heq, norm_mul ((z+x-1)^4*(w+x-1))]
    exact le_mul_of_one_le_right (norm_nonneg ((z+x-1)^4*(w+x-1))) h
  have hn : (z-1)^4*(w-1) ≠ 0 := by simp [z,w,hy]
  exact (norm_pos_iff.mpr hn).not_ge hle

theorem nonzero_right {g : ℂ → ℂ} (hd : Differentiable ℂ g) (h1 : g 1 ≠ 0)
    (hg : ∀ s : ℂ, 1 < s.re → g s = (s-1)*dedekindZeta K s)
    {s : ℂ} (hs : s.re = 1) : g s ≠ 0 := by
  have he : s = 1 + I*s.im := by
    simpa only [hs, ofReal_one, mul_comm] using (re_add_im s).symm
  rw [he]
  by_cases hi : s.im = 0
  · simpa [hi] using h1
  exact boundary K hd hg hi

end UnitDistance.MixedTower.Zeta
