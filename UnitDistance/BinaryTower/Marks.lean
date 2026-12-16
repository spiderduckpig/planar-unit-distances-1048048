module

public import UnitDistance.BinaryTower.ProfileSix.Geometry.SIntegerWitnessGraph
public import UnitDistance.BinaryTower.SixGeometry

@[expose] public section

/-!
# Finite terms in the six-mark construction

At two widths the split places of norm 2401 and 14641 contribute the
required period even before adding any other split place. For the other
places the logarithmic gain already includes their residue penalty.
-/
namespace UnitDistance.BinaryTower.ProfileSix
open Witness Analytic
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

def seven : Place := ⟨2401,2,by decide⟩
def eleven : Place := ⟨14641,1,by decide⟩

def loss (x : Place) := Real.log (1-1/residueCard x)
def gain (x : Place) := finiteLogFunctional x + loss x
def logPeriod (x : Place) := (periodPower x:ℝ)*Real.log (residueCard x)

def other (x : Place) : Prop :=
  x.width = 1 ∧ 49 ≤ residueCard x ∧ residueCard x ≤ 2890000

theorem gain_pos (x : Place) (h : other x) : 0 ≤ gain x := by
  have he : gain x = Six.unitGain (residueCard x) := by
    unfold gain loss finiteLogFunctional Six.unitGain
    rw [periodPower,h.1]
    norm_num [increment,Six.increment]
  rw [he]
  exact (show (0:ℝ) < 1/500 by norm_num).le.trans (Six.extras h.2.1 h.2.2).le

theorem period_nonneg (x : Place) : 0 ≤ logPeriod x :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (residueCard_gt_one x).le)

theorem score_marks : gain seven/12 + gain eleven/24 = Six.marked := by
  norm_num [gain,seven,eleven,finiteLogFunctional,periodPower,residueCard,loss,increment,
    Six.marked,Six.increment,Six.period]
  <;> ring

theorem period_marks : logPeriod seven/12 + logPeriod eleven/24 = Six.period := by
  norm_num [logPeriod,seven,eleven,periodPower,residueCard,Six.period]
  <;> ring

variable {S : Type*} [Fintype S]

structure Marks (v : S → Place) (d : ℝ) where
  A : Finset S
  B : Finset S
  disjoint : Disjoint A B
  count₇ : (A.card : ℝ) = d/12
  count₁₁ : (B.card : ℝ) = d/24
  at₇ : ∀ i ∈ A, v i = seven
  at₁₁ : ∀ i ∈ B, v i = eleven
  rest : ∀ i, i ∉ A → i ∉ B → other (v i)

namespace Marks
variable {v : S → Place} {d : ℝ} (m : Marks v d)
include m

theorem lower (f : Place → ℝ) (hf : ∀ x, other x → 0 ≤ f x) :
    (f seven / 12 + f eleven / 24) * d ≤ ∑ i, f (v i) := by
  have h₇ : ∑ i ∈ m.A, f (v i) = ∑ _i ∈ m.A, f seven :=
    Finset.sum_congr rfl (fun i hi => congrArg f (m.at₇ i hi))
  have h₁₁ : ∑ i ∈ m.B, f (v i) = ∑ _i ∈ m.B, f eleven :=
    Finset.sum_congr rfl (fun i hi => congrArg f (m.at₁₁ i hi))
  calc
    _ = ∑ i ∈ m.A ∪ m.B, f (v i) := by
      rw [Finset.sum_union m.disjoint,h₇,h₁₁,Finset.sum_const,Finset.sum_const,
        nsmul_eq_mul,nsmul_eq_mul,m.count₇,m.count₁₁]
      ring
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro i _ hi
      exact hf _ (m.rest i (fun h => hi (Finset.mem_union_left _ h))
        (fun h => hi (Finset.mem_union_right _ h)))

theorem period (hd : 0 < d) : Six.period ≤ Witness.periodRate v d := by
  rw [← period_marks]
  exact (le_div_iff₀ hd).mpr (m.lower logPeriod (fun x _ => period_nonneg x))

theorem profit (hd : 0 < d) {r η : ℝ}
    (h : r + ∑ i, loss (v i) ≤ (Six.conservativeTail + η)*d) :
    Six.marked - Six.conservativeTail - η ≤ Witness.finiteRate v d - r/d := by
  have hm := m.lower gain gain_pos
  rw [score_marks] at hm
  simp only [gain,Finset.sum_add_distrib] at hm
  rw [Witness.finiteRate,← sub_div]
  apply (le_div_iff₀ hd).mpr
  linarith

end Marks
end
end UnitDistance.BinaryTower.ProfileSix
