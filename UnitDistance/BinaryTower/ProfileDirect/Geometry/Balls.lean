module

public import UnitDistance.BinaryTower.ProfileDirect.Witness
public import UnitDistance.LocalOperator
public import UnitDistance.BinaryTower.MarginDirect

@[expose] public section

/-!
# Two-by-two shells at the marked places

The local profile has weights one, two identical side entries and a corner.
Both noncentral weights vanish at the ordinary width-one places.
At width zero only the side entries are active, each with weight 2/(5q).
-/
namespace UnitDistance.BinaryTower.ProfileDirect
open MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

structure Place where
  q : ℕ
  width : ℕ
  gt : 1 < q

namespace Witness
def residueCard (v : Place) : ℝ := v.q
def periodPower (v : Place) : ℕ := v.width
theorem residueCard_gt_one (v : Place) : 1 < residueCard v := by
  unfold residueCard
  exact_mod_cast v.gt

def edge (v : Place) : ℝ :=
  if v.width = 0 then (2/5)/residueCard v else if v.width = 2 ∧ v.q = 729 then 766/10^6 else 0
def corner (v : Place) : ℝ := if v.width = 2 ∧ v.q = 729 then 3/10^7 else 0

theorem edge_nonneg (v : Place) : 0 ≤ edge v := by
  have hq := zero_lt_one.trans (residueCard_gt_one v)
  unfold edge
  split_ifs <;> positivity
theorem corner_nonneg (v : Place) : 0 ≤ corner v := by unfold corner; split <;> norm_num

def finiteLp (v : Place) : ℝ :=
  1 + 2*(residueCard v-1)*edge v^p + (residueCard v-1)^2*corner v^p

def finiteEnergy (v : Place) : ℝ :=
  let r := residueCard v-1
  let k := (periodPower v:ℝ)+1
  k + 4*edge v + 2*(k*r + (r-1))*edge v^2 +
    4*r*edge v*corner v + (k*r^2+2*r*(r-1))*corner v^2

theorem finiteLp_pos (v : Place) : 0 < finiteLp v := by
  have hr := sub_pos.mpr (residueCard_gt_one v)
  have ha := edge_nonneg v
  have hb := corner_nonneg v
  unfold finiteLp
  positivity

theorem finiteEnergy_pos (v : Place) : 0 < finiteEnergy v := by
  have h₂ : (2:ℝ) ≤ residueCard v := by
    unfold residueCard
    exact_mod_cast (show 2 ≤ v.q from v.gt)
  have hr : 0 < residueCard v-1 := by linarith
  have hs : 0 ≤ residueCard v-1-1 := by linarith
  have ha := edge_nonneg v
  have hb := corner_nonneg v
  dsimp only [finiteEnergy]
  positivity

def finiteLogFunctional (v : Place) :=
  Real.log (finiteEnergy v) - (1+increment)*Real.log (finiteLp v) -
    increment * periodPower v * Real.log (residueCard v)

def shellWeightNat (v : Place) (x : ℕ × ℕ) : ℝ :=
  if x.1 = 0 then (if x.2 = 0 then 1 else edge v)
  else if x.2 = 0 then edge v else corner v

theorem shellWeightNat_nonneg (v : Place) (x : ℕ × ℕ) : 0 ≤ shellWeightNat v x := by
  unfold shellWeightNat
  split_ifs <;> first | exact zero_le_one | exact edge_nonneg v | exact corner_nonneg v

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    {μ : Measure G} (v : Place) (B : Local.BallSystem G μ (residueCard v))

def localShellProfile : G × G → ℝ :=
  B.shellProfile (periodPower v) (Finset.range 2 ×ˢ Finset.range 2) (shellWeightNat v)

theorem localShellProfile_moment [SFinite μ] :
    (∫ x, localShellProfile v B x ^ p ∂μ.prod μ) =
      residueCard v ^ periodPower v * finiteLp v := by
  rw [localShellProfile, B.shellProfile_moment (lt_trans zero_lt_one (residueCard_gt_one v))
    _ _ _ (ne_of_gt witness_basic.2.2.1), Finset.sum_product]
  apply congrArg (fun r : ℝ => residueCard v ^ periodPower v * r)
  simp [Finset.sum_range_succ,shellWeightNat,finiteLp,Local.shellMass]
  ring

variable {U : Type*} [MeasurableSpace U] (S : B.ReciprocalSteps U)
    (ν : Measure U) [IsProbabilityMeasure ν]

theorem localShellProfile_energy [MeasurableAdd₂ G] [SFinite μ] [μ.IsAddRightInvariant]
    (hs : ∀ n, Measurable (S.step n)) :
    (∫ x, localShellProfile v B x *
      B.displacementOperator S ν (localShellProfile v B) x ∂μ.prod μ) =
      residueCard v ^ periodPower v * finiteEnergy v := by
  rw [localShellProfile, B.shellProfile_operator_eq S ν
    (lt_trans zero_lt_one (residueCard_gt_one v)) hs]
  apply congrArg (fun r : ℝ => residueCard v ^ periodPower v * r)
  simp [Finset.sum_product,Finset.sum_range_succ,shellWeightNat,finiteEnergy,
    Local.shellMass,Local.shellKernel,Local.shellD]
  ring

end Witness
end
end UnitDistance.BinaryTower.ProfileDirect
