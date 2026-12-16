-- Specialized from UnitDistance.MixedTower.Geometry.TensorFiniteFunctional (see lean/NOTICE).
-- Adapted from UnitDistance.Sqrt241.Geometry.TensorFiniteFunctional (see lean/NOTICE).
module

public import UnitDistance.TensorFiniteFunctional
public import UnitDistance.BinaryTower.ProfileDirect.Geometry.TensorFiniteProfiles
public import UnitDistance.BinaryTower.ProfileDirect.Geometry.Balls
public import UnitDistance.BinaryTower.ProfileDirect.Target
public import UnitDistance.BinaryTower.ProfileDirect.Witness

@[expose] public section
set_option backward.privateInPublic true

/-! Copy of `UnitDistance.TensorFiniteFunctional` for the witness `UnitDistance.BinaryTower.ProfileDirect.Witness`:
only its witness-dependent declarations, moved to `UnitDistance.BinaryTower.ProfileDirect`;
generic declarations are used from the original. -/
set_option autoImplicit false


/-!
# Exact finite-place tensor functional

The finite masses below are the proved ordinary local integrals of the actual
two-by-two shell witness. Their product normalization is exactly the exponential of
the sum of the published local logarithmic functionals. Counting places of
each prescribed type then gives the degree-normalized finite profit.
-/

noncomputable section
open MeasureTheory
open scoped Classical BigOperators

namespace UnitDistance.BinaryTower.ProfileDirect.Witness

/-- The independently evaluated actual local overlap integral. -/
def finiteOverlapMass (v : Place) : ℝ :=
  residueCard v ^ periodPower v *
    finiteEnergy v

theorem finiteOverlapMass_pos (v : Place) : 0 < finiteOverlapMass v :=
  mul_pos (pow_pos (zero_lt_one.trans (residueCard_gt_one v)) _)
    (finiteEnergy_pos v)

theorem finiteLogFunctional_eq_log_mass (v : Place) :
    finiteLogFunctional v = Real.log (finiteOverlapMass v) -
      (1+increment)*Real.log (residueCard v^periodPower v*finiteLp v) := by
  have hQ := pow_pos (zero_lt_one.trans (residueCard_gt_one v)) (periodPower v)
  have hE := finiteEnergy_pos v
  rw [finiteOverlapMass, Real.log_mul hQ.ne' hE.ne',
    Real.log_mul hQ.ne' (finiteLp_pos v).ne']
  simp only [Real.log_pow, finiteLogFunctional]
  ring

section Integral
variable {G U : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
  [MeasurableSpace U] {μ : Measure G} [SFinite μ] [μ.IsAddRightInvariant]
  (v : Place) (B : Local.BallSystem G μ (residueCard v))
  (S : B.ReciprocalSteps U) (ν : Measure U) [IsProbabilityMeasure ν]

/-- Identification with the literal Haar/counting/unit overlap integral. -/
theorem localShellProfile_profileEnergy (hs : ∀ n, Measurable (S.step n)) :
    B.profileEnergy S ν (localShellProfile v B) = finiteOverlapMass v := by
  rw [localShellProfile, B.shellProfile_energy_operator S ν
    (zero_lt_one.trans (residueCard_gt_one v)) hs]
  exact localShellProfile_energy v B S ν hs

end Integral

variable {ι : Type*} [Fintype ι] (v : ι → Place)

/-- Product of the exact local overlap masses. -/
def tensorFiniteOverlapMass : ℝ := ∏ i, finiteOverlapMass (v i)

theorem tensorFiniteOverlapMass_pos : 0 < tensorFiniteOverlapMass v :=
  Finset.prod_pos (fun i _ => finiteOverlapMass_pos (v i))

/-- The actual tensor overlap divided by the p-mass to the required power. -/
def tensorFiniteFunctional : ℝ :=
  tensorFiniteOverlapMass v / (tensorFiniteMass v)^(1+increment)

theorem tensorFiniteFunctional_pos : 0 < tensorFiniteFunctional v :=
  div_pos (tensorFiniteOverlapMass_pos v)
    (Real.rpow_pos_of_pos (tensorFiniteMass_pos v) _)

theorem log_tensorFiniteFunctional :
    Real.log (tensorFiniteFunctional v) = ∑ i, finiteLogFunctional (v i) := by
  rw [tensorFiniteFunctional,
    Real.log_div (tensorFiniteOverlapMass_pos v).ne'
      (Real.rpow_pos_of_pos (tensorFiniteMass_pos v) _).ne',
    Real.log_rpow (tensorFiniteMass_pos v), tensorFiniteOverlapMass,
    Real.log_prod (fun i _ => (finiteOverlapMass_pos (v i)).ne'),
    tensorFiniteMass, Real.log_prod (fun i _ => by
      positivity [residueCard_gt_one (v i), finiteLp_pos (v i)])]
  simp_rw [finiteLogFunctional_eq_log_mass]
  rw [Finset.sum_sub_distrib, Finset.mul_sum]

theorem tensorFiniteFunctional_eq_exp :
    tensorFiniteFunctional v = Real.exp (∑ i, finiteLogFunctional (v i)) := by
  rw [← log_tensorFiniteFunctional, Real.exp_log (tensorFiniteFunctional_pos v)]

end UnitDistance.BinaryTower.ProfileDirect.Witness
