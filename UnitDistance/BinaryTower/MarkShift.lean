module

public import UnitDistance.BinaryTower.Shift

@[expose] public section

/-!
# Passage to a common abscissa under any fixed root-discriminant bound

The field-uniform archimedean estimate uses just the upper bound L.
The pole term disappears when the degrees diverge.
-/
namespace UnitDistance.BinaryTower.Increment
open Filter NumberField NumberField.InfinitePlace DedekindResidue UnitDistance.NumberFieldAnalysis
open UnitDistance.BinaryTower.Debit Octic.Critical
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

variable (L : ℝ)

def uniformDelta (ε : ℝ) := ε/2*L + |realArch (1+ε) - realArch 1| +
  |complexArch (1+ε) - complexArch 1|

theorem uniformDelta_zero : Tendsto (uniformDelta L) (𝓝 0) (𝓝 0) := by
  have h : Tendsto (fun ε : ℝ => 1+ε) (𝓝 0) (𝓝 1) := by
    simpa using (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).const_add 1
  have ht := (((tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).div_const 2).mul_const L).add
    (((arch_cont.1.tendsto.comp h).sub_const (realArch 1)).abs)
  unfold uniformDelta
  simpa [Function.comp_def] using ht.add
    (((arch_cont.2.tendsto.comp h).sub_const (complexArch 1)).abs)

section
variable (K : Type) [Field K] [NumberField K]

theorem arch_bound (hd : Real.log (rootDiscriminant K) ≤ L)
    {ε : ℝ} (hε : 0 ≤ ε) : |arch K (1+ε) - arch K 1| ≤ uniformDelta L ε := by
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
  unfold uniformDelta
  exact add_le_add (ht.trans (add_le_add (mul_le_mul_of_nonneg_left hd (by positivity))
    (aux _ _ h₁ (by linarith)))) (aux _ _ h₂ (by linarith))

theorem variation_under (hz : OnLine K) (hd : Real.log (rootDiscriminant K) ≤ L)
    {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1/4) :
    0 ≤ logCompletion K (1+ε) - logCompletion K 1 ∧
    logCompletion K (1+ε) - logCompletion K 1 ≤
      12*ε*((pole 2 - pole (1+ε))/deg K + uniformDelta L 1 + uniformDelta L ε) := by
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
    have h1 := (abs_le.mp (arch_bound L K hd (show (0:ℝ) ≤ 1 by norm_num))).2
    rw [one_add_one_eq_two] at h1
    have h2 := (abs_le.mp (arch_bound L K hd hε.le)).1
    rw [log_shifted K (show (1:ℝ)<2 by norm_num), log_shifted K hs,sub_div]
    linarith only [h1,h2,rate_anti K hs (show 1+ε ≤ 2 by linarith)]

end

def uniformAllowance (ε : ℝ) := 3*uniformDelta L ε + 12*ε*(uniformDelta L 1 + uniformDelta L ε)

theorem uniformAllowance_zero : Tendsto (uniformAllowance L) (𝓝 0) (𝓝 0) := by
  have h := (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0))
  unfold uniformAllowance
  simpa using ((uniformDelta_zero L).const_mul 3).add ((h.const_mul 12).mul ((uniformDelta_zero L).const_add (uniformDelta L 1)))

section
variable (K F : Type) [Field K] [Field F] [NumberField K] [NumberField F] [Algebra F K]

theorem rel_estimate_under (hq : Module.finrank F K = 2) (hz : OnLine K) (hf : OnLine F)
    (hd : Real.log (rootDiscriminant K) ≤ L)
    (hr : Real.log (rootDiscriminant F) ≤ L)
    {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1/4) :
    rel K F ≤ 2*zetaRate K (1+ε) - zetaRate F (1+ε) + uniformAllowance L ε + fixedCost ε/deg F := by
  have hs : 1 < 1+ε := by linarith
  have h₁ := (variation_under L K hz hd hε he).1
  have h₂ := (variation_under L F hf hr hε he).2
  rw [log_shifted K hs,log_one K,degree_two K F hq] at h₁
  rw [log_shifted F hs,log_one F] at h₂
  have ha := (abs_le.mp (arch_bound L K hd hε.le)).2
  have hb := (abs_le.mp (arch_bound L F hr hε.le)).1
  rw [rel_eq K F hq,uniformAllowance,fixedCost]
  simp only [div_eq_mul_inv,mul_inv_rev] at h₁ h₂ ⊢
  linarith only [h₁,h₂,ha,hb]

end

theorem shift_under_pos (K F : ℕ → Type)
    [∀ j, Field (K j)] [∀ j, NumberField (K j)]
    [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra (F j) (K j)]
    (hq : ∀ j, Module.finrank (F j) (K j) = 2)
    (ht : Tendsto (fun j => (Module.finrank ℚ (F j):ℝ)) atTop atTop)
    (hz : ∀ j, OnLine (K j)) (hf : ∀ j, OnLine (F j))
    (hd : ∀ j, Real.log (rootDiscriminant (K j)) ≤ L)
    (hr : ∀ j, Real.log (rootDiscriminant (F j)) ≤ L)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : ℝ, 1 < s ∧ ∀ᶠ j in atTop, rel (K j) (F j) ≤
      2*zetaRate (K j) s - zetaRate (F j) s + δ := by
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,hε,he,ha⟩ := (hpos.and (((ge_mem_nhds (show (0:ℝ) < 1/4 by norm_num) :
    ∀ᶠ ε in 𝓝 (0:ℝ), ε ≤ 1/4).and ((uniformAllowance_zero L).eventually
    (gt_mem_nhds (half_pos hδ)))).filter_mono nhdsWithin_le_nhds)).exists
  have hl : Tendsto (fun j => fixedCost ε / deg (F j)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  refine ⟨1+ε,by linarith,?_⟩
  filter_upwards [hl.eventually (gt_mem_nhds (half_pos hδ))] with j hj
  have hu := rel_estimate_under L _ _ (hq j) (hz j) (hf j) (hd j) (hr j) hε he
  change uniformAllowance L ε < δ/2 at ha
  change fixedCost ε/deg (F j) < δ/2 at hj
  linarith only [hu,ha,hj]

theorem shift_under (K F : ℕ → Type)
    [∀ j, Field (K j)] [∀ j, NumberField (K j)]
    [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra (F j) (K j)]
    (hq : ∀ j, Module.finrank (F j) (K j) = 2)
    (ht : Tendsto (fun j => (Module.finrank ℚ (F j):ℝ)) atTop atTop)
    (hz : ∀ j, OnLine (K j)) (hf : ∀ j, OnLine (F j))
    (hd : ∀ j, Real.log (rootDiscriminant (K j)) ≤ L)
    (hr : ∀ j, Real.log (rootDiscriminant (F j)) ≤ L) :
    StrongShift K F :=
  shift_under_pos L K F hq ht hz hf hd hr (δ := 1/1000000) (by norm_num)

end
end UnitDistance.BinaryTower.Increment
