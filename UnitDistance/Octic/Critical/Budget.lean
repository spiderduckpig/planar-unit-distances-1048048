module

public import UnitDistance.Octic.Critical.PrimeSide

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

/-!
# Prime norm budget for growing totally complex fields

We use the critical-line condition only through the finite Gaussian
estimate. Adapted from UnitDistance.TsfasmanVladutPrimeLimits.
-/

noncomputable section
open NumberField Filter Topology MeasureTheory Set
namespace UnitDistance.Octic.Critical
open NumberFieldAnalysis

variable (Ks : ℕ → Type*) [∀ j, Field (Ks j)] [∀ j, NumberField (Ks j)]

theorem finite_weight_limit_le (beta : ℕ → ℝ)
    (hcounts : ∀ q, Tendsto (fun j => normalizedPrimeNormCount (Ks j) (q+2))
      atTop (𝓝 (beta q)))
    (hdegree : Tendsto (fun j => Module.finrank ℚ (Ks j)) atTop atTop)
    {ell e arch pole : ℝ}
    (hdisc : ∀ᶠ j in atTop, Real.log (rootDiscriminant (Ks j)) ≤ ell)
    (J : Finset ℕ)
    (hfield : ∀ᶠ j in atTop,
      2*(∑ q ∈ J, (primeNormCount (Ks j) (q+2) : ℝ)*weight e (q+2)) ≤
        Real.log (absoluteDiscriminant (Ks j)) +
          (Module.finrank ℚ (Ks j) : ℝ)*arch + pole) :
    ∑ q ∈ J, beta q*weight e (q+2) ≤ (ell+arch)/2 := by
  have hd : Tendsto (fun j => (Module.finrank ℚ (Ks j) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hdegree
  have hleft : Tendsto
      (fun j => 2*(∑ q ∈ J, normalizedPrimeNormCount (Ks j) (q+2)*weight e (q+2)))
      atTop (𝓝 (2*(∑ q ∈ J, beta q*weight e (q+2)))) :=
    (tendsto_finsetSum J (fun q _ => (hcounts q).mul_const _)).const_mul 2
  have hright : Tendsto
      (fun j => ell+arch+pole/(Module.finrank ℚ (Ks j) : ℝ)) atTop (𝓝 (ell+arch)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hd) :
        Tendsto (fun j => ell+arch+pole/(Module.finrank ℚ (Ks j) : ℝ))
          atTop (𝓝 (ell+arch+0)))
  have hbound : ∀ᶠ j in atTop,
      2*(∑ q ∈ J, normalizedPrimeNormCount (Ks j) (q+2)*weight e (q+2)) ≤
        ell+arch+pole/(Module.finrank ℚ (Ks j) : ℝ) := by
    filter_upwards [hdisc, hfield] with j hj hjfield
    have hjpos : (0:ℝ) < Module.finrank ℚ (Ks j) := by
      exact_mod_cast Module.finrank_pos (R := ℚ) (M := Ks j)
    rw [tv_log_rootDiscriminant] at hj
    have heq :
        2*(∑ q ∈ J, normalizedPrimeNormCount (Ks j) (q+2)*weight e (q+2)) =
          (2*(∑ q ∈ J, (primeNormCount (Ks j) (q+2) : ℝ)*weight e (q+2)))/
            (Module.finrank ℚ (Ks j) : ℝ) := by
      rw [div_eq_mul_inv, mul_assoc, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro q _
      unfold normalizedPrimeNormCount
      ring
    rw [heq]
    calc
      _ ≤ (Real.log (absoluteDiscriminant (Ks j))+
          (Module.finrank ℚ (Ks j) : ℝ)*arch+pole)/(Module.finrank ℚ (Ks j) : ℝ) :=
        div_le_div_of_nonneg_right hjfield hjpos.le
      _ = Real.log (absoluteDiscriminant (Ks j))/(Module.finrank ℚ (Ks j) : ℝ)+
          arch+pole/(Module.finrank ℚ (Ks j) : ℝ) := by
        field_simp
      _ ≤ _ := by linarith
  have h := le_of_tendsto_of_tendsto hleft hright hbound
  linarith

def cap (ell : ℝ) := (ell - Real.eulerMascheroniConstant - Real.log (8*Real.pi))/2

theorem budget (beta : ℕ → ℝ)
    (hcounts : ∀ q, Tendsto (fun j => normalizedPrimeNormCount (Ks j) (q+2))
      atTop (𝓝 (beta q)))
    (hdegree : Tendsto (fun j => Module.finrank ℚ (Ks j)) atTop atTop)
    (hcomplex : ∀ᶠ j in atTop, InfinitePlace.nrRealPlaces (Ks j) = 0)
    {ell : ℝ} (hdisc : ∀ᶠ j in atTop, Real.log (rootDiscriminant (Ks j)) ≤ ell)
    (hz : ∀ᶠ j in atTop, OnLine (Ks j)) :
    Summable (fun q : ℕ => beta q*cost (q+2)) ∧
      (∑' q : ℕ, beta q*cost (q+2)) ≤ cap ell := by
  have hq (q : ℕ) : 1 < (q:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) q]
  have hn (q : ℕ) : 0 ≤ beta q*cost (q+2) :=
    mul_nonneg (primeNormCount_limit_nonneg Ks beta hcounts q) (cost_pos (hq q)).le
  have hs (J : Finset ℕ) : ∑ q ∈ J, beta q*cost (q+2) ≤ cap ell := by
    have hl : Tendsto (fun e => ∑ q ∈ J, beta q*weight e (q+2)) (𝓝[>] 0)
        (𝓝 (∑ q ∈ J, beta q*cost (q+2))) :=
      tendsto_finsetSum J fun q _ => (weight_limit (hq q)).const_mul _
    have hr : Tendsto (fun e => (ell + (-(Real.eulerMascheroniConstant+Real.log (8*Real.pi)) +
        ∫ x in Ioi (0:ℝ), arch e x))/2) (𝓝[>] 0) (𝓝 (cap ell)) := by
      have hm := ((arch_limit.const_add (-(Real.eulerMascheroniConstant+Real.log (8*Real.pi))))
        |>.const_add ell).div_const 2
      convert hm using 2
      unfold cap
      ring
    apply le_of_tendsto_of_tendsto hl hr
    filter_upwards [self_mem_nhdsWithin] with e he
    apply finite_weight_limit_le Ks beta hcounts hdegree (pole := pole e) hdisc
    filter_upwards [hz,hcomplex] with j hj hK
    exact field_bound (Ks j) hj hK he J
  exact ⟨summable_of_sum_le hn hs, Real.tsum_le_of_sum_le hn hs⟩

end UnitDistance.Octic.Critical
