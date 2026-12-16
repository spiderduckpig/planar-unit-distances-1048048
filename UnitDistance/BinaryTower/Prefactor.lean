module

public import UnitDistance.BinaryTower.AbsoluteZeta
public import UnitDistance.BinaryTower.SixDebit

@[expose] public section

/-! Uniform archimedean control in the passage from the completion to the Euler product. -/
namespace UnitDistance.BinaryTower.Increment
open Filter NumberField NumberField.InfinitePlace DedekindResidue
open UnitDistance.NumberFieldAnalysis
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

def realArch (s : ℝ) := Real.log (Real.pi ^ (-(s/2)) * Real.Gamma (s/2))
def complexArch (s : ℝ) := Real.log (2 * (2*Real.pi) ^ (-s) * Real.Gamma s)

def delta (ε : ℝ) := ε/2*Analytic.Six.ℓ + |realArch (1+ε) - realArch 1| +
  |complexArch (1+ε) - complexArch 1|

theorem arch_cont :
    ContinuousAt realArch 1 ∧ ContinuousAt complexArch 1 := by
  have hG : ContinuousAt Real.Gamma 1 :=
    (Real.differentiableAt_Gamma (fun n => by
      have := Nat.cast_nonneg (α := ℝ) n; linarith)).continuousAt
  have hGh : ContinuousAt (fun x : ℝ => Real.Gamma (x/2)) 1 :=
    ContinuousAt.comp (f := fun x : ℝ => x/2) (x := 1)
      (Real.differentiableAt_Gamma (fun n => by
        have := Nat.cast_nonneg (α := ℝ) n; linarith)).continuousAt (by fun_prop)
  have hP : ContinuousAt (fun x : ℝ => Real.pi ^ (-(x/2))) 1 :=
    ContinuousAt.comp (f := fun x : ℝ => -(x/2)) (x := 1)
      (Real.continuous_const_rpow Real.pi_ne_zero).continuousAt
      (continuousAt_id.div_const 2).neg
  have hT : ContinuousAt (fun x : ℝ => (2*Real.pi) ^ (-x)) 1 :=
    ContinuousAt.comp (f := fun x : ℝ => -x) (x := 1)
      (Real.continuous_const_rpow (mul_ne_zero two_ne_zero Real.pi_ne_zero)).continuousAt
      continuousAt_id.neg
  have ha := Real.Gamma_pos_of_pos (by norm_num : (0:ℝ)<1/2)
  have hb := Real.Gamma_pos_of_pos (by norm_num : (0:ℝ)<1)
  constructor
  · exact (hP.mul hGh).log (by dsimp; positivity)
  · exact ((continuousAt_const.mul hT).mul hG).log (by dsimp; positivity)

theorem delta_zero : Tendsto delta (𝓝 0) (𝓝 0) := by
  have h : Tendsto (fun ε : ℝ => 1+ε) (𝓝 0) (𝓝 1) := by
    simpa using (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).const_add 1
  have ht := (((tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).div_const 2).mul_const Analytic.Six.ℓ).add
    (((arch_cont.1.tendsto.comp h).sub_const (realArch 1)).abs)
  unfold delta
  simpa [Function.comp_def] using ht.add
    (((arch_cont.2.tendsto.comp h).sub_const (complexArch 1)).abs)

variable (K : Type) [Field K] [NumberField K]

def deg : ℝ := Module.finrank ℚ K

theorem degree_pos : 0 < deg K := by
  unfold deg
  exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)

def arch (s : ℝ) := Real.log (dedekindCompletionPrefactorReal K s) / deg K

theorem arch_eq {s : ℝ} (hs : 0 < s) :
    arch K s = s/2*Real.log (rootDiscriminant K) + ((nrRealPlaces K:ℝ)/deg K)*realArch s +
      ((nrComplexPlaces K:ℝ)/deg K)*complexArch s := by
  have hD : 0 < |(discr K:ℝ)| := by rw [← absoluteDiscriminant_eq_abs]; exact absoluteDiscriminant_pos _
  have hG := Real.Gamma_pos_of_pos hs
  have hH := Real.Gamma_pos_of_pos (half_pos hs)
  unfold arch dedekindCompletionPrefactorReal realArch complexArch
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_rpow hD,
    rootDiscriminant,Real.log_rpow (absoluteDiscriminant_pos K),absoluteDiscriminant_eq_abs,deg]
  ring

theorem arch_diff (hd : Real.log (rootDiscriminant K) ≤ Analytic.Six.ℓ)
    {ε : ℝ} (hε : 0 ≤ ε) : |arch K (1+ε) - arch K 1| ≤ delta ε := by
  have hp := degree_pos K
  have hc : (nrRealPlaces K:ℝ)+2*nrComplexPlaces K = deg K := by
    unfold deg; exact_mod_cast card_add_two_mul_card_eq_rank K
  have h₁ := Nat.cast_nonneg (α:=ℝ) (nrRealPlaces K)
  have h₂ := Nat.cast_nonneg (α:=ℝ) (nrComplexPlaces K)
  have hnd : 0 ≤ Real.log (rootDiscriminant K) := by
    rw [rootDiscriminant,Real.log_rpow (absoluteDiscriminant_pos K)]
    have hnat : 1 ≤ absoluteDiscriminant K := by
      unfold absoluteDiscriminant
      exact_mod_cast (Int.natAbs_pos.mpr (discr_ne_zero K))
    exact mul_nonneg (by positivity) (Real.log_nonneg hnat)
  have aux (x y : ℝ) (hx : 0 ≤ x) (hu : x ≤ deg K) : |x/deg K * y| ≤ |y| := by
    rw [abs_mul,abs_of_nonneg (div_nonneg hx hp.le)]
    exact mul_le_of_le_one_left (abs_nonneg y) ((div_le_one hp).mpr hu)
  rw [arch_eq K (by linarith : 0 < 1+ε),arch_eq K (by norm_num : (0:ℝ)<1)]
  have he := abs_add_le (ε/2*Real.log (rootDiscriminant K) +
    (nrRealPlaces K:ℝ)/deg K * (realArch (1+ε) - realArch 1))
    ((nrComplexPlaces K:ℝ)/deg K * (complexArch (1+ε) - complexArch 1))
  have ht := abs_add_le (ε/2*Real.log (rootDiscriminant K))
    ((nrRealPlaces K:ℝ)/deg K * (realArch (1+ε) - realArch 1))
  rw [abs_of_nonneg (show 0 ≤ ε/2*Real.log (rootDiscriminant K) by positivity)] at ht
  apply le_trans (le_of_eq (congrArg abs (by ring))) (he.trans ?_)
  unfold delta
  exact add_le_add (ht.trans (add_le_add (mul_le_mul_of_nonneg_left hd (by positivity))
    (aux _ _ h₁ (by linarith)))) (aux _ _ h₂ (by linarith))

end
end UnitDistance.BinaryTower.Increment
