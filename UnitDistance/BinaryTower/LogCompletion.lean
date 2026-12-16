module

public import UnitDistance.BinaryTower.Prefactor

@[expose] public section

/-! The two real formulas for the normalized absolute completed function,
and a field-uniform upper bound for its increment. -/
namespace UnitDistance.BinaryTower.Increment
open NumberField DedekindResidue UnitDistance.NumberFieldAnalysis
open UnitDistance.BinaryTower.Debit Octic.Critical
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

def pole (s : ℝ) := Real.log (s*(s-1))

variable (K : Type) [Field K] [NumberField K]

def logCompletion (s : ℝ) := Real.log (size K (s-1/2)) / deg K
def res := Real.log (dedekindZeta_residue K) / deg K

theorem move (s : ℝ) :
    size K (s-1/2) = ‖completedDedekindZetaEntire K (s:ℂ)‖ := by
  simp [size,centered,centeredRelativeFactor]

theorem log_one : logCompletion K 1 = arch K 1 + res K := by
  have h₁ := dedekindCompletionPrefactorReal_pos K (show (0:ℝ)<1 by norm_num)
  have h₂ := dedekindZeta_residue_pos K
  rw [logCompletion,move,Complex.ofReal_one,completedDedekindEntire_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos h₁ h₂),Real.log_mul h₁.ne' h₂.ne',
    add_div,arch,res]

theorem log_shifted {s : ℝ} (hs : 1 < s) :
    logCompletion K s = pole s / deg K + arch K s + zetaRate K s := by
  have hp : 0 < s := by linarith
  have h₁ := dedekindCompletionPrefactorReal_pos K hp
  have h₂ := dedekindZeta_re_pos K hs
  have he : completedDedekindZetaEntire K (s:ℂ) =
      ((s*(s-1) * (dedekindCompletionPrefactorReal K s * (dedekindZeta K s).re) : ℝ) : ℂ) := by
    have hs₀ : (s:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have hs₁ : (s:ℂ) ≠ 1 := by exact_mod_cast hs.ne'
    rw [completedDedekindZetaEntire_eq K hs₀ hs₁,completedDedekindZeta_real K hs,
      completedZetaPrefactor_ofReal]
    conv => lhs; rw [dedekindZeta_eq_ofReal_re K hs]
    push_cast
    rfl
  have h₃ := mul_pos hp (sub_pos.mpr hs)
  rw [logCompletion,move,he,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (mul_pos h₃ (mul_pos h₁ h₂)),Real.log_mul h₃.ne' (mul_pos h₁ h₂).ne',
    Real.log_mul h₁.ne' h₂.ne',← add_assoc,add_div,add_div,arch,pole,zetaRate,deg]

theorem rate_anti {s t : ℝ} (hs : 1 < s) (ht : s ≤ t) : zetaRate K t ≤ zetaRate K s := by
  refine div_le_div_of_nonneg_right ?_ (degree_pos K).le
  exact hasSum_le (fun v => primeEulerLog_antitone_exponent (primeIdeal_absNorm_gt_one K v)
    (by linarith) ht) (dedekindZeta_log_hasSum K (hs.trans_le ht)) (dedekindZeta_log_hasSum K hs)

theorem variation (hz : OnLine K) (hd : Real.log (rootDiscriminant K) ≤ Analytic.Six.ℓ)
    {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1/4) :
    0 ≤ logCompletion K (1+ε) - logCompletion K 1 ∧
    logCompletion K (1+ε) - logCompletion K 1 ≤
      12*ε*((pole 2 - pole (1+ε))/deg K + delta 1 + delta ε) := by
  obtain ⟨⟨h₀,_,_,hm⟩,hm'⟩ := estimate K hz hε he
  have hu : logCompletion K (1+ε) - logCompletion K 1 ≤
      12*ε*(logCompletion K 2 - logCompletion K (1+ε)) := by
    unfold logCompletion
    rw [show (1:ℝ)-1/2=1/2 by norm_num,show (2:ℝ)-1/2=3/2 by norm_num,
      show 1+ε-1/2=1/2+ε by ring,← sub_div,← sub_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hm (degree_pos K).le
  constructor
  · unfold logCompletion
    rw [show (1:ℝ)-1/2=1/2 by norm_num,show 1+ε-1/2=1/2+ε by ring]
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Real.log_le_log h₀ hm') (degree_pos K).le)
  · refine hu.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hs : 1 < 1+ε := by linarith
    have h1 := (abs_le.mp (arch_diff K hd (show (0:ℝ) ≤ 1 by norm_num))).2
    rw [one_add_one_eq_two] at h1
    have h2 := (abs_le.mp (arch_diff K hd hε.le)).1
    rw [log_shifted K (show (1:ℝ)<2 by norm_num), log_shifted K hs,sub_div]
    linarith only [h1,h2,rate_anti K hs (show 1+ε ≤ 2 by linarith)]

end
end UnitDistance.BinaryTower.Increment
