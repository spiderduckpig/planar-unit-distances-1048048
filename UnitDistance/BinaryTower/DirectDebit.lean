module

public import UnitDistance.BinaryTower.SixDebit
public import UnitDistance.BinaryTower.MarginDirect

@[expose] public section

/-!
# Deducting small Euler terms in the direct construction

Keep the full Euler term through norm 1,690,000. Up to norm
49,000,000 keep only the excess of its elementary upper bound over
a fixed share of the Gaussian budget, capped at the term itself.
Beyond this range the budget covers the whole term.
-/
namespace UnitDistance.BinaryTower.DirectDebit
open Analytic NumberFieldAnalysis Octic.Critical Finset
open Debit (zetaRate rel)
open NumberField Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
noncomputable section

def small : Finset ℕ := range 48999999

theorem mem_small {q : ℕ} : q ∈ small ↔ q+2 ≤ 49000000 := by
  rw [small,mem_range]; omega

def short (s : ℝ) (q : ℕ) : ℝ :=
  if q ≤ 49000000 then
    if q ≤ 1690000 then primeEulerLog q s
    else min (primeEulerLog q s) (max 0 (1 / ((q:ℝ)-1) - cost q / 123950))
  else 0

theorem short_small {s : ℝ} {q : ℕ} (hq : q ≤ 1690000) :
    short s q = primeEulerLog q s := by
  rw [short, ite_eq_left (by omega : q ≤ 49000000), ite_eq_left hq]

theorem short_large {s : ℝ} {q : ℕ} (hq : 1690000 < q) :
    short s q ≤ max 0 (1 / ((q:ℝ)-1) - (Real.log q / (Real.sqrt q-1)) / 123950) := by
  rw [short, ite_eq_right hq.not_ge, cost]
  split
  · exact min_le_right _ _
  · exact le_max_left _ _

theorem short_bounds {s : ℝ} (hs : 0 < s) {q : ℕ} (hq : 1 < q) :
    0 ≤ short s q ∧ short s q ≤ primeEulerLog q s := by
  have h := primeEulerLog_nonneg hq hs
  unfold short
  split
  · split
    · exact ⟨h, le_rfl⟩
    · exact ⟨le_min h (le_max_left _ _), min_le_left _ _⟩
  · exact ⟨le_rfl, h⟩

def finiteDebit (β : ℕ → ℝ) (s : ℝ) := ∑ q ∈ small, β q * short s (q+2)

def debit (K : Type) [Field K] [NumberField K] (s : ℝ) :=
  finiteDebit (fun q => normalizedPrimeNormCount K (q+2)) s

theorem direct_tail {q : ℕ} (hq : 49000000 ≤ q) {s : ℝ} (hs : 1 ≤ s) :
    primeEulerLog q s ≤ cost q / 123950 := by
  have hn : 49000000 ≤ (q:ℝ) := by exact_mod_cast hq
  have hr : 7000 ≤ Real.sqrt q := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
    exact hq
  have hl : 17706/1000 ≤ Real.log q := by
    have h := Sqrt241.Numerics.log_ge_of_le_logLo (y := 49000000) (lo := 17706/1000)
      (by norm_num) (by decide +kernel)
    push_cast at h
    exact h.trans (Real.log_le_log (by norm_num) hn)
  have hm : 123950 ≤ Real.log q * (Real.sqrt q+1) := by
    nlinarith
  have hpos : 0 < Real.sqrt q-1 := by linarith
  have heq : (q:ℝ)-1 = (Real.sqrt q-1)*(Real.sqrt q+1) := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q)]
  refine (euler_upper (by omega : 1 < q) hs).trans ?_
  rw [cost, heq]
  have hp : 0 < Real.sqrt q+1 := by positivity
  field_simp
  nlinarith

theorem euler_le_short {q : ℕ} (hq : 1 < q) {s : ℝ} (hs : 1 ≤ s) :
    primeEulerLog q s ≤ short s q + cost q / 123950 := by
  have hp : 0 ≤ cost q / 123950 :=
    div_nonneg (cost_pos (by exact_mod_cast hq)).le (by norm_num)
  by_cases hm : q ≤ 49000000
  · rw [short, ite_eq_left hm]
    split
    · exact le_add_of_nonneg_right hp
    · rw [← sub_le_iff_le_add]
      exact le_min (sub_le_self _ hp)
        ((sub_le_sub_right (euler_upper hq hs) _).trans (le_max_right _ _))
  · rw [short, ite_eq_right hm, zero_add]
    exact direct_tail (by omega) hs

set_option maxRecDepth 28000 in
set_option maxHeartbeats 6000000 in
private theorem gamma_bound : (5754:ℝ)/10000 < Real.eulerMascheroniConstant := by
  have h := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 280
  have hh : (621378:ℚ)/100000 < harmonic 280 := by decide +kernel
  have hH := (Rat.cast_lt (K := ℝ)).mpr hh
  push_cast at hH
  have hl := Sqrt241.Numerics.log_le_of_logHi_le (y := 281) (hi := 563836/100000)
    (by norm_num) (by decide +kernel)
  push_cast at hl
  rw [Real.eulerMascheroniSeq] at h
  norm_num only [Nat.cast_ofNat,show (280:ℝ)+1=281 by norm_num] at h
  linarith

theorem tail_direct : cap D18.ℓ / 123950 < 137/100000000 ∧
    (137:ℝ)/100000000 + 1/100000000 ≤ D18.conservativeTail := by
  constructor
  · unfold cap
    rw [Real.log_mul (show (8:ℝ) ≠ 0 by norm_num) Real.pi_pos.ne']
    linarith [D18.disc.2,gamma_bound,log_scale8.1,log_pi.1]
  · norm_num [D18.conservativeTail]

theorem charge_direct (β : ℕ → ℝ) (hb : ∀ q, β q ∈ Set.Icc (0:ℝ) 1)
    (hsum : Summable (fun q : ℕ => β q*cost (q+2)))
    (hcap : (∑' q : ℕ, β q*cost (q+2)) ≤ cap D18.ℓ)
    {s : ℝ} (hs : 1 < s) :
    (∑' q, β q*primeEulerLog (q+2) s) < finiteDebit β s + 137/100000000 := by
  let f (q : ℕ) := β q * primeEulerLog (q+2) s
  let g (q : ℕ) := β q * cost (q+2)
  have hg (q : ℕ) := primeEulerLog_nonneg (q := q+2) (by omega) (zero_lt_one.trans hs)
  have ha : Summable f := by
    apply (summable_primeEulerLog_all_norms hs).of_nonneg_of_le
    · exact fun q => mul_nonneg (hb q).1 (hg q)
    · exact fun q => mul_le_of_le_one_left (hg q) (hb q).2
  have h₁ : ∑ q ∈ small, f q ≤ finiteDebit β s + (∑ q ∈ small, g q) / 123950 := by
    rw [finiteDebit, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun q _ => ?_)
    have hx := euler_le_short (q := q+2) (by omega) hs.le
    push_cast at hx
    dsimp only [f,g]
    rw [mul_div_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left hx (hb _).1
  have h₂ : ∑' q : {q // q ∉ small}, f q ≤ (∑' q : {q // q ∉ small}, g q) / 123950 := by
    rw [← tsum_div_const]
    refine Summable.tsum_le_tsum (fun q => ?_) (ha.subtype _) ((hsum.subtype _).div_const _)
    have hn : q.val ∉ small := q.property
    rw [mem_small] at hn
    have hx := direct_tail (q := q.val+2) (by omega) hs.le
    push_cast at hx
    dsimp only [f,g]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hx (hb _).1
  have hb' : (∑' q, g q) ≤ cap D18.ℓ := hcap
  have hh : Summable g := hsum
  rw [← hh.sum_add_tsum_subtype_compl small] at hb'
  change (∑' q, f q) < _
  rw [← ha.sum_add_tsum_subtype_compl small]
  linarith only [h₁,h₂,hb',tail_direct.1]

variable (K F : ℕ → Type)
    [∀ j, Field (K j)] [∀ j, NumberField (K j)]
    [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra (F j) (K j)]

theorem zeta_direct
    (hd : Tendsto (fun j => Module.finrank ℚ (K j)) atTop atTop)
    (hc : ∀ j, InfinitePlace.nrRealPlaces (K j) = 0)
    (hr : ∀ j, Real.log (rootDiscriminant (K j)) ≤ D18.ℓ)
    (hz : ∀ j, OnLine (K j))
    {s : ℝ} (hs : 1 < s) :
    ∀ᶠ j in atTop, zetaRate (K j) s < debit (K j) s + 137/100000000 := by
  by_contra h
  have hf : ∃ᶠ j in atTop, debit (K j) s + 137/100000000 ≤ zetaRate (K j) s := by
    simpa only [not_lt] using (Filter.not_eventually.mp h)
  obtain ⟨u,hu,he⟩ := Filter.exists_seq_forall_of_frequently hf
  obtain ⟨β,φ,hφ,hβ,hn,hl⟩ :=
    exists_subsequence_normalized_dedekindZeta_limits (fun i => K (u i))
  have ht : Tendsto (fun i => u (φ i)) atTop atTop := hu.comp hφ.tendsto_atTop
  obtain ⟨hsum,hcap⟩ := budget (fun i => K (u (φ i))) β hn
    (hd.comp ht) (.of_forall fun _ => hc _) (.of_forall fun _ => hr _)
    (.of_forall fun _ => hz _)
  have hi (T : Finset ℕ) :
      Tendsto (fun i => ∑ q ∈ T, normalizedPrimeNormCount (K (u (φ i))) (q+2) *
        short s (q+2)) atTop (𝓝 (∑ q ∈ T, β q * short s (q+2))) :=
    tendsto_finsetSum T (fun q _ => (hn q).mul_const (short s (q+2)))
  have hm : Tendsto (fun i => debit (K (u (φ i))) s) atTop (𝓝 (finiteDebit β s)) := hi small
  exact (charge_direct β hβ hsum hcap hs).not_ge
    (le_of_tendsto_of_tendsto (hm.add_const (137/100000000)) (hl s hs) (.of_forall fun i => he (φ i)))

end
end UnitDistance.BinaryTower.DirectDebit
