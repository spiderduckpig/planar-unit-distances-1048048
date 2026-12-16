module

public import UnitDistance.BinaryTower.ProfileDirect.Geometry.SIntegerWitnessGraph
public import UnitDistance.BinaryTower.DirectGeometry
public import UnitDistance.BinaryTower.ShellZero

@[expose] public section

/-! The prescribed d/18 pairs of norm 729 use width two.
Pairs through norm 1300² use width one outside the mark. Larger pairs use
width zero and a positive side weight. Their gain pays a partial Euler term. -/
namespace UnitDistance.BinaryTower.ProfileDirect
open UnitDistance.BinaryTower.ProfileDirect.Witness Analytic
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

def mainMark : Place := ⟨729,2,by decide⟩

def loss (x : Place) :=
  if residueCard x ≤ 1690000 then Real.log (1-1/residueCard x)
  else -max 0 (1/(residueCard x-1) -
    (Real.log (residueCard x) / (Real.sqrt (residueCard x)-1))/123950)
def gain (x : Place) := finiteLogFunctional x + loss x
def logPeriod (x : Place) := (periodPower x:ℝ)*Real.log (residueCard x)

def other (x : Place) : Prop :=
  (x.width = 1 ∧ 3 ≤ residueCard x ∧ residueCard x ≤ 1690000) ∨
  (x.width = 0 ∧ 1690000 < residueCard x ∧ residueCard x ≤ 49000000)

theorem gain_pos (x : Place) (h : other x) : 0 ≤ gain x := by
  have hp := witness_basic.2.2.1.ne'
  rcases h with h|h
  · have he : gain x = D18.unitGain (residueCard x) := by
      rw [gain, loss, ite_eq_left h.2.2]
      norm_num [finiteLogFunctional, D18.unitGain, finiteEnergy, finiteLp, edge,
        corner, h.1, Real.zero_rpow hp, periodPower, increment, D18.increment]
    rw [he]
    exact (show (0:ℝ) < 1/3000 by norm_num).le.trans (D18.extras h.2.1 h.2.2).le
  · rw [gain, loss, ite_eq_right (not_le.mpr h.2.1), ← sub_eq_add_neg, sub_nonneg]
    have hr := ShellZero.gain h.2.1.le h.2.2 increment_pos.le (by norm_num [increment])
    simp only [finiteLogFunctional, finiteEnergy, finiteLp, edge, corner, periodPower, h.1,
      ite_true, Nat.cast_zero, zero_add, one_mul, show (0 : ℕ) ≠ 2 by decide,
      false_and, ite_false, mul_zero, zero_mul, add_zero, sub_zero, Real.zero_rpow hp,
      sq (0:ℝ)]
    rw [p]
    exact hr

theorem period_nonneg (x : Place) : 0 ≤ logPeriod x :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (residueCard_gt_one x).le)

theorem shell_gain :
    Real.log 3 + 18 * (23925/10^9) ≤
      Real.log (finiteEnergy mainMark) - (1+increment)*Real.log (finiteLp mainMark) := by
  apply Shell.gain increment_pos.le (by norm_num [increment]) _ (finiteLp_pos mainMark)
  · norm_num [finiteEnergy, edge, corner, periodPower, mainMark, residueCard]
  · norm_num [finiteLp, edge, corner, mainMark, residueCard, p]

theorem score_marks : D18.marked ≤ gain mainMark/18 := by
  have h : 1-1/residueCard mainMark = 728/729 := by norm_num [residueCard, mainMark]
  have he : D18.increment = increment := by norm_num [D18.increment,increment]
  have hq : residueCard mainMark = 729 := by norm_num [residueCard,mainMark]
  have hw : (periodPower mainMark : ℝ) = 2 := by norm_num [periodPower,mainMark]
  have hm : residueCard mainMark ≤ 1690000 := by rw [hq]; norm_num
  rw [D18.marked,he,D18.period,gain,loss,ite_eq_left hm,h]
  change _ ≤ (Real.log (finiteEnergy mainMark) - (1+increment)*Real.log (finiteLp mainMark) -
    increment * (periodPower mainMark:ℝ) * Real.log (residueCard mainMark) +
    Real.log (728/729))/18
  rw [hw,hq]
  linarith only [shell_gain]

theorem period_marks : logPeriod mainMark/18 = D18.period := by
  norm_num [logPeriod,mainMark,periodPower,residueCard,D18.period]

variable {S : Type*} [Fintype S]

structure Marks (v : S → Place) (d : ℝ) where
  A : Finset S
  count : (A.card : ℝ) = d/18
  at_mark : ∀ i ∈ A, v i = mainMark
  rest : ∀ i, i ∉ A → other (v i)
  size : (Fintype.card S : ℝ) ≤ 100000000*d

namespace Marks
variable {v : S → Place} {d : ℝ} (m : Marks v d)
include m

theorem lower (f : Place → ℝ) (hf : ∀ x, other x → 0 ≤ f x) :
    (f mainMark / 18) * d ≤ ∑ i, f (v i) := by
  have ha : ∑ i ∈ m.A, f (v i) = ∑ _i ∈ m.A, f mainMark :=
    Finset.sum_congr rfl (fun i hi => congrArg f (m.at_mark i hi))
  calc
    _ = ∑ i ∈ m.A, f (v i) := by
      rw [ha,Finset.sum_const,nsmul_eq_mul,m.count]
      ring
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ hi => hf _ (m.rest i hi))

theorem period (hd : 0 < d) : D18.period ≤ Witness.periodRate v d := by
  rw [← period_marks]
  exact (le_div_iff₀ hd).mpr (m.lower logPeriod (fun x _ => period_nonneg x))

theorem variance (hd : 0 < d) : VarianceBudget v d := by
  apply variance_of_card v hd m.size
  intro i hw
  by_cases h : i ∈ m.A
  · rw [m.at_mark i h]
    exact show 729 ≤ 49000000 by decide
  rcases m.rest i h with h₁|h₀
  · rw [h₁.1] at hw
    contradiction
  · have hq := h₀.2.2
    unfold residueCard at hq
    exact_mod_cast hq

theorem profit (hd : 0 < d) {r η : ℝ}
    (h : r + ∑ i, loss (v i) ≤ (D18.conservativeTail + η)*d) :
    D18.marked - D18.conservativeTail - η ≤ Witness.finiteRate v d - r/d := by
  have hm := (mul_le_mul_of_nonneg_right score_marks hd.le).trans (m.lower gain gain_pos)
  simp only [gain,Finset.sum_add_distrib] at hm
  rw [Witness.finiteRate,← sub_div]
  apply (le_div_iff₀ hd).mpr
  linarith

end Marks
end
end UnitDistance.BinaryTower.ProfileDirect
