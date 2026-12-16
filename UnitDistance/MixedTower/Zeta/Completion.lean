module

public import UnitDistance.MixedTower.Zeta.Boundary
public import UnitDistance.Octic.Critical.Weil

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1400000

/-!
# Comparing the two zeta normalizations

This module is independent of the proof of the critical-line theorem.
It translates a statement about an entire continuation of (s−1)ζ(s)
on the open strip to the exact condition for the Gaussian budget.
-/

noncomputable section
open NumberField Complex Filter Topology DedekindResidue
namespace UnitDistance.MixedTower.Zeta

variable (K : Type) [Field K] [NumberField K]

private theorem disc_ne : ((|discr K| : ℝ) : ℂ) ≠ 0 := by
  simp only [ne_eq, Complex.ofReal_eq_zero]
  have := discr_ne_zero K
  positivity

theorem entire_eq {g : ℂ → ℂ} (hd : Differentiable ℂ g)
    (hg : ∀ s : ℂ, 1 < s.re → g s = (s-1)*dedekindZeta K s)
    {s : ℂ} (hs : 0 < s.re) :
    completedDedekindZetaEntire K s = s * completedZetaPrefactor K s * g s := by
  let U := {z : ℂ | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hA : AnalyticOnNhd ℂ (completedDedekindZetaEntire K) U :=
    fun z _ => analyticAt_completedDedekindZetaEntire K z
  have hB : AnalyticOnNhd ℂ (fun z => z * completedZetaPrefactor K z * g z) U := by
    refine DifferentiableOn.analyticOnNhd ?_ hU
    intro z hz
    have hΓ : DifferentiableAt ℂ (gammaFactor K) z :=
      ((differentiableAt_Gammaℝ_of_re_pos hz).pow _).mul
        ((differentiableAt_Gammaℂ_of_re_pos hz).pow _)
    have hP : DifferentiableAt ℂ (completedZetaPrefactor K) z :=
      ((differentiableAt_id.div_const 2).const_cpow (Or.inl (disc_ne K))).mul hΓ
    exact ((differentiableAt_id.mul hP).mul (hd z)).differentiableWithinAt
  have he : completedDedekindZetaEntire K =ᶠ[𝓝 (2:ℂ)]
      (fun z => z * completedZetaPrefactor K z * g z) := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (2:ℂ) ∈ {z : ℂ | 1 < z.re})] with z h
    change 1 < z.re at h
    have hz0 : z ≠ 0 := by rintro rfl; norm_num at h
    have hz1 : z ≠ 1 := by rintro rfl; norm_num at h
    rw [completedDedekindZetaEntire_eq K hz0 hz1,
        completedDedekindZeta_eq_of_one_lt_re K h, hg z h]
    ring
  exact hA.eqOn_of_preconnected_of_eventuallyEq hB (convex_halfSpace_re_gt 0).isPreconnected
    (by norm_num [U] : (2:ℂ) ∈ U) he hs

theorem online {g : ℂ → ℂ} (hd : Differentiable ℂ g) (h1 : g 1 ≠ 0)
    (hg : ∀ s : ℂ, 1 < s.re → g s = (s-1)*dedekindZeta K s)
    (hz : ∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1/2) :
    Octic.Critical.OnLine K := by
  have hzero (s : ℂ) (hs : 0 < s.re) (h : completedDedekindZetaEntire K s = 0) :
      g s = 0 := by
    rw [entire_eq K hd hg hs] at h
    refine (mul_eq_zero.mp h).resolve_left (mul_ne_zero ?_ ?_)
    · rintro rfl
      norm_num at hs
    · exact mul_ne_zero (fun he => disc_ne K ((cpow_eq_zero_iff _ _).mp he).1)
        (gammaFactor_ne_zero_of_re_pos K hs)
  have hedge (s : ℂ) (hs : s.re = 1) (h : completedDedekindZetaEntire K s = 0) :
      False := nonzero_right K hd h1 hg hs (hzero s (by linarith) h)
  intro s h
  obtain ⟨ha,hb⟩ := re_mem_of_completedDedekindZetaEntire_eq_zero K h
  have hs : 0 < s.re := by
    by_contra! hn
    exact hedge (1-s) (by simp; linarith) (by rw [completedDedekindZetaEntire_one_sub, h])
  exact hz s hs (lt_of_le_of_ne hb fun e => hedge s e h) (hzero s hs h)

end UnitDistance.MixedTower.Zeta
