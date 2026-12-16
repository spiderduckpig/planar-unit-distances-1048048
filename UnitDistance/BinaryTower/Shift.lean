module

public import UnitDistance.BinaryTower.LogCompletion

@[expose] public section

/-!
# Uniform passage to an ordinary zeta quotient

Use separate completed factors for the upper and lower fields. The two
pole factors cancel except for a term tending to zero with inverse
degree. No square root of minus one in the top field is needed.
-/
namespace UnitDistance.BinaryTower.Increment
open Filter NumberField DedekindResidue UnitDistance.NumberFieldAnalysis
open UnitDistance.BinaryTower.Debit Octic.Critical
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

def allowance (ε : ℝ) := 3*delta ε + 12*ε*(delta 1 + delta ε)
def fixedCost (ε : ℝ) := 12*ε*(pole 2 - pole (1+ε))

theorem allowance_zero : Tendsto allowance (𝓝 0) (𝓝 0) := by
  have h := (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0))
  unfold allowance
  simpa using (delta_zero.const_mul 3).add ((h.const_mul 12).mul (delta_zero.const_add (delta 1)))

section
variable (K F : Type) [Field K] [Field F] [NumberField K] [NumberField F] [Algebra F K]

theorem degree_two (hq : Module.finrank F K = 2) : deg K = 2*deg F := by
  have he := Module.finrank_mul_finrank ℚ F K
  rw [hq] at he
  unfold deg
  exact_mod_cast (show Module.finrank ℚ K = 2 * Module.finrank ℚ F by omega)

theorem rel_eq (hq : Module.finrank F K = 2) : rel K F = 2*res K - res F := by
  have h := degree_pos F
  rw [rel,relativeResidue,Real.log_div (dedekindZeta_residue_pos K).ne'
    (dedekindZeta_residue_pos F).ne',res,res,degree_two K F hq]
  change (_ - _) / deg F = _
  field_simp
  <;> ring

theorem rel_estimate (hq : Module.finrank F K = 2) (hz : OnLine K) (hf : OnLine F)
    (hd : Real.log (rootDiscriminant K) ≤ Analytic.Six.ℓ)
    (hr : Real.log (rootDiscriminant F) ≤ Analytic.Six.ℓ)
    {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1/4) :
    rel K F ≤ 2*zetaRate K (1+ε) - zetaRate F (1+ε) + allowance ε + fixedCost ε/deg F := by
  have hs : 1 < 1+ε := by linarith
  have h₁ := (variation K hz hd hε he).1
  have h₂ := (variation F hf hr hε he).2
  rw [log_shifted K hs,log_one K,degree_two K F hq] at h₁
  rw [log_shifted F hs,log_one F] at h₂
  have ha := (abs_le.mp (arch_diff K hd hε.le)).2
  have hb := (abs_le.mp (arch_diff F hr hε.le)).1
  rw [rel_eq K F hq,allowance,fixedCost]
  simp only [div_eq_mul_inv,mul_inv_rev] at h₁ h₂ ⊢
  linarith only [h₁,h₂,ha,hb]

end

def StrongShift (K F : ℕ → Type)
    [∀ j, Field (K j)] [∀ j, NumberField (K j)]
    [∀ j, Field (F j)] [∀ j, NumberField (F j)] : Prop :=
  ∃ s : ℝ, 1 < s ∧ ∀ᶠ j in atTop, rel (K j) (F j) ≤
    2*zetaRate (K j) s - zetaRate (F j) s + 1/1000000

theorem shift (K F : ℕ → Type)
    [∀ j, Field (K j)] [∀ j, NumberField (K j)]
    [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra (F j) (K j)]
    (hq : ∀ j, Module.finrank (F j) (K j) = 2)
    (ht : Tendsto (fun j => (Module.finrank ℚ (F j):ℝ)) atTop atTop)
    (hz : ∀ j, OnLine (K j)) (hf : ∀ j, OnLine (F j))
    (hd : ∀ j, Real.log (rootDiscriminant (K j)) ≤ Analytic.Six.ℓ)
    (hr : ∀ j, Real.log (rootDiscriminant (F j)) ≤ Analytic.Six.ℓ) :
    StrongShift K F := by
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,hε,he,ha⟩ := (hpos.and (((ge_mem_nhds (show (0:ℝ) < 1/4 by norm_num) :
    ∀ᶠ ε in 𝓝 (0:ℝ), ε ≤ 1/4).and (allowance_zero.eventually
    (gt_mem_nhds (show (0:ℝ) < 1/2000000 by norm_num)))).filter_mono nhdsWithin_le_nhds)).exists
  have hl : Tendsto (fun j => fixedCost ε / deg (F j)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  refine ⟨1+ε,by linarith,?_⟩
  filter_upwards [hl.eventually (gt_mem_nhds (show (0:ℝ)<1/2000000 by norm_num))] with j hj
  have hu := rel_estimate _ _ (hq j) (hz j) (hf j) (hd j) (hr j) hε he
  change allowance ε < 1/2000000 at ha
  change fixedCost ε/deg (F j) < 1/2000000 at hj
  linarith only [hu,ha,hj]

end
end UnitDistance.BinaryTower.Increment
