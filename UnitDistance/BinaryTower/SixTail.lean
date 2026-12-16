module

public import UnitDistance.Octic.Critical.Tail
public import UnitDistance.PrimeNormCountLimits
public import UnitDistance.BinaryTower.MarginSix

@[expose] public section

/-!
# Residue debit outside the selected range

For every abscissa above one use the Gaussian budget for the limiting
prime counts. All norms through 2,890,000 are kept at the same abscissa.
The tail is below 10⁻⁵ even without deducting any of the known norms
from the budget.
-/
namespace UnitDistance.BinaryTower.Debit
open Analytic NumberFieldAnalysis Octic.Critical Finset
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

def small : Finset ℕ := range 2889999

theorem mem_small {q : ℕ} : q ∈ small ↔ q+2 ≤ 2890000 := by
  rw [small,mem_range]; omega

def finiteDebit (β : ℕ → ℝ) (s : ℝ) := ∑ q ∈ small, β q * primeEulerLog (q+2) s

theorem tail_allowance : cap Six.ℓ / 21750 < 1/100000 ∧ (1:ℝ)/100000 < Six.conservativeTail := by
  constructor
  · unfold cap
    rw [Real.log_mul (show (8:ℝ) ≠ 0 by norm_num) Real.pi_pos.ne']
    linarith [Six.disc.2,Octic.gamma_lower,log_scale8.1,log_pi.1]
  · unfold Six.conservativeTail
    apply (lt_div_iff₀ (show 0 < 1700 * Real.log 2890000 by linarith [log_limit.1])).mpr
    linarith [Six.disc.1,log_scale8.2,log_pi.2,log_limit.2]

theorem charge (β : ℕ → ℝ) (hb : ∀ q, β q ∈ Set.Icc (0:ℝ) 1)
    (hsum : Summable (fun q : ℕ => β q*cost (q+2)))
    (hcap : (∑' q : ℕ, β q*cost (q+2)) ≤ cap Six.ℓ)
    {s : ℝ} (hs : 1 < s) :
    (∑' q, β q*primeEulerLog (q+2) s) < finiteDebit β s + 1/100000 := by
  let f (q : ℕ) := β q * primeEulerLog (q+2) s
  let g (q : ℕ) := β q * cost (q+2)
  have hg (q : ℕ) := primeEulerLog_nonneg (q := q+2) (by omega) (zero_lt_one.trans hs)
  have ha : Summable f := by
    apply (summable_primeEulerLog_all_norms hs).of_nonneg_of_le
    · exact fun q => mul_nonneg (hb q).1 (hg q)
    · exact fun q => mul_le_of_le_one_left (hg q) (hb q).2
  have h₁ : ∑ q ∈ small, f q ≤ finiteDebit β s := le_rfl
  have h₂ : ∑' q : {q // q ∉ small}, f q ≤ (∑' q : {q // q ∉ small}, g q) / 21750 := by
    rw [← tsum_div_const]
    refine Summable.tsum_le_tsum (fun q => ?_) (ha.subtype _) ((hsum.subtype _).div_const _)
    have hn : q.val ∉ small := q.property
    rw [mem_small] at hn
    have hx := euler_tail (q := q.val+2) (by omega) hs.le
    push_cast at hx
    dsimp only [f,g]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hx (hb _).1
  have h₃ : 0 ≤ ∑ q ∈ small, g q := sum_nonneg (fun q _ =>
    mul_nonneg (hb _).1 (cost_pos (by have := Nat.cast_nonneg (α:=ℝ) q; linarith)).le)
  have hb' : (∑' q, g q) ≤ cap Six.ℓ := hcap
  have hh : Summable g := hsum
  rw [← hh.sum_add_tsum_subtype_compl small] at hb'
  change (∑' q, f q) < _
  rw [← ha.sum_add_tsum_subtype_compl small]
  refine add_lt_add_of_le_of_lt h₁ (lt_of_le_of_lt h₂ ?_)
  linarith only [h₃,hb',tail_allowance.1]

end
end UnitDistance.BinaryTower.Debit
