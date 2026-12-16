module

public import UnitDistance.BinaryTower.ProfileSix.Witness
public import UnitDistance.LocalOperator
public import UnitDistance.BinaryTower.MarginSix

@[expose] public section

/-!
# One ball at each split place

For a residue cardinal q and local width k use the characteristic
function of the valuation ring times the ball of radius q^k.
There is no restriction on how the list of split places varies with
the field. All finite logarithmic energy variances vanish.
-/
namespace UnitDistance.BinaryTower.ProfileSix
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

def finiteLp (_ : Place) : ℝ := 1
def finiteEnergy (v : Place) : ℝ := (periodPower v:ℝ)+1
theorem finiteLp_pos (v : Place) : 0 < finiteLp v := zero_lt_one
theorem finiteEnergy_pos (v : Place) : 0 < finiteEnergy v := by unfold finiteEnergy; positivity
def finiteLogFunctional (v : Place) :=
  Real.log ((periodPower v:ℝ)+1) - increment * periodPower v * Real.log (residueCard v)

def shellWeightNat (_ : Place) (_ : ℕ × ℕ) : ℝ := 1
theorem shellWeightNat_nonneg (v : Place) (x : ℕ × ℕ) : 0 ≤ shellWeightNat v x :=
  zero_le_one

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    {μ : Measure G} (v : Place) (B : Local.BallSystem G μ (residueCard v))

def localShellProfile : G × G → ℝ :=
  B.shellProfile (periodPower v) (Finset.range 1 ×ˢ Finset.range 1) (shellWeightNat v)

theorem localShellProfile_moment [SFinite μ] :
    (∫ x, localShellProfile v B x ^ p ∂μ.prod μ) =
      residueCard v ^ periodPower v * finiteLp v := by
  rw [localShellProfile, B.shellProfile_moment (lt_trans zero_lt_one (residueCard_gt_one v))
    _ _ _ (ne_of_gt witness_basic.2.2.1), Finset.sum_product]
  simp [Finset.sum_range_one,shellWeightNat,finiteLp,Local.shellMass]

variable {U : Type*} [MeasurableSpace U] (S : B.ReciprocalSteps U)
    (ν : Measure U) [IsProbabilityMeasure ν]

theorem localShellProfile_energy [MeasurableAdd₂ G] [SFinite μ] [μ.IsAddRightInvariant]
    (hs : ∀ n, Measurable (S.step n)) :
    (∫ x, localShellProfile v B x *
      B.displacementOperator S ν (localShellProfile v B) x ∂μ.prod μ) =
      residueCard v ^ periodPower v * finiteEnergy v := by
  rw [localShellProfile, B.shellProfile_operator_eq S ν
    (lt_trans zero_lt_one (residueCard_gt_one v)) hs]
  simp [Finset.sum_product,Finset.sum_range_one,shellWeightNat,finiteEnergy,
    Local.shellMass,Local.shellKernel,Local.shellD]

end Witness
end
end UnitDistance.BinaryTower.ProfileSix
