module

public import UnitDistance.Octic.Critical.Weil
public import UnitDistance.TsfasmanVladutPrimeRegroup
public import UnitDistance.TsfasmanVladutPrimeLimits

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

/-!
# Removing the Gaussian damping

The archimedean error tends to zero. At each norm we recover all
prime powers with weight log(q)/(√q-1).
-/

noncomputable section
namespace UnitDistance.Octic.Critical
open NumberFieldAnalysis MeasureTheory Set Filter Topology

theorem arch_le {e x : ℝ} (he : 0 ≤ e) (he' : e ≤ 1) (hx : 0 < x) :
    ‖arch e x‖ ≤ 2*tvArchIntegrand 1 x := by
  have hpos : 0 < Real.sinh (x/2) := Real.sinh_pos_iff.mpr (by linarith)
  have ht : Real.exp (-e*x^2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he) (sq_nonneg x))
  unfold arch tvArchIntegrand
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ht)),
    mul_left_comm (2:ℝ),neg_one_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h : Real.exp (-x) / Real.cosh (x/2) ≤ Real.exp (-x) :=
    div_le_self (Real.exp_pos _).le (Real.one_le_cosh _)
  rcases le_total x 1 with hl|hl
  · have hm : Real.exp (-x) ≤ Real.exp (-e*x^2) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right he' (sq_nonneg x)])
    linarith
  · have hm : Real.exp (-x) ≤ 1/2 := by
      rw [Real.exp_neg,← one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [Real.add_one_le_exp x]
    linarith [Real.exp_pos (-e*x^2)]

theorem arch_limit :
    Tendsto (fun e : ℝ => ∫ x in Ioi (0:ℝ), arch e x) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioi (0:ℝ))) (F := arch) (f := fun _ => (0:ℝ)) (l := 𝓝[>] 0)
    (fun x => 2*tvArchIntegrand 1 x)
  have hp : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e ∧ e ≤ 1 :=
    by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with e he he'
      exact ⟨he,le_of_lt he'⟩
  have hm : ∀ᶠ e : ℝ in 𝓝[>] 0, AEStronglyMeasurable (arch e) (volume.restrict (Ioi 0)) := by
    exact .of_forall fun e => by unfold arch; fun_prop
  have hu : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)),
      ‖arch e x‖ ≤ 2*tvArchIntegrand 1 x := by
    filter_upwards [hp] with e he
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact arch_le he.1.le he.2 hx
  have hl : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), Tendsto (fun e => arch e x) (𝓝[>] 0) (𝓝 0) := by
    exact .of_forall fun x => by
      have hc : ContinuousAt (fun e => arch e x) 0 := by unfold arch; fun_prop
      simpa [arch] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simpa using h hm hu ((integrableOn_tvArchIntegrand (by norm_num : (0:ℝ) ≤ 1)).const_mul 2) hl

def term (e q : ℝ) (m : ℕ) :=
  ((Real.sqrt q)⁻¹)^(m+1) * Real.exp (-e*(((m+1:ℕ):ℝ)*Real.log q)^2)

def weight (e q : ℝ) := Real.log q * ∑' m : ℕ, term e q m
def cost (q : ℝ) := Real.log q / (Real.sqrt q - 1)

theorem sqrt_pos {q : ℝ} (hq : 1 < q) : 1 < Real.sqrt q := by
  simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one hq

theorem geometric {q : ℝ} (hq : 1 < q) :
    HasSum (fun m : ℕ => ((Real.sqrt q)⁻¹)^(m+1)) (Real.sqrt q - 1)⁻¹ := by
  have hs := sqrt_pos hq
  have h := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ (Real.sqrt q)⁻¹)
    (inv_lt_one_of_one_lt₀ hs)).mul_right (Real.sqrt q)⁻¹
  simp_rw [pow_succ]
  convert h using 1
  field_simp

theorem term_nonneg (e q : ℝ) (m : ℕ) : 0 ≤ term e q m := by unfold term; positivity

theorem term_le {e : ℝ} (he : 0 ≤ e) (q : ℝ) (m : ℕ) :
    term e q m ≤ ((Real.sqrt q)⁻¹)^(m+1) := by
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he) (sq_nonneg _)))

theorem summable_terms {e q : ℝ} (he : 0 ≤ e) (hq : 1 < q) : Summable (term e q) :=
  (geometric hq).summable.of_nonneg_of_le (term_nonneg e q) (term_le he q)

theorem weight_nonneg (e : ℝ) {q : ℝ} (hq : 1 < q) : 0 ≤ weight e q :=
  mul_nonneg (Real.log_nonneg hq.le) (tsum_nonneg (term_nonneg e q))

theorem cost_pos {q : ℝ} (hq : 1 < q) : 0 < cost q :=
  div_pos (Real.log_pos hq) (sub_pos.mpr (sqrt_pos hq))

theorem weight_limit {q : ℝ} (hq : 1 < q) :
    Tendsto (fun e => weight e q) (𝓝[>] 0) (𝓝 (cost q)) := by
  unfold weight cost
  rw [div_eq_mul_inv,← (geometric hq).tsum_eq]
  apply Tendsto.const_mul
  apply tendsto_tsum_of_dominated_convergence (geometric hq).summable
  · intro m
    have hc : ContinuousAt (fun e => term e q m) 0 := by unfold term; fun_prop
    simpa [term] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  · filter_upwards [self_mem_nhdsWithin] with e he
    intro m
    rw [Real.norm_eq_abs,abs_of_nonneg (term_nonneg e q m)]
    exact term_le (le_of_lt he) q m

end UnitDistance.Octic.Critical
