-- Specialized from UnitDistance.MixedTower.Geometry.SIntegerWitnessPeriodSeparation (see lean/NOTICE).
-- Adapted from UnitDistance.Sqrt241.Geometry.SIntegerWitnessPeriodSeparation (see lean/NOTICE).
module

public import UnitDistance.SIntegerWitnessPeriodSeparation
public import UnitDistance.BinaryTower.ProfileSix.Geometry.SIntegerWitnessProfile
public import UnitDistance.BinaryTower.ProfileSix.Geometry.TensorFiniteFunctional
public import UnitDistance.RelativeClassNumber
public import UnitDistance.IdealScale
public import UnitDistance.BinaryTower.ProfileSix.Geometry.Balls
public import UnitDistance.BinaryTower.ProfileSix.Witness

@[expose] public section
set_option backward.privateInPublic true

/-! Copy of `UnitDistance.SIntegerWitnessPeriodSeparation` for the witness `UnitDistance.BinaryTower.ProfileSix.Witness`:
only its witness-dependent declarations, moved to `UnitDistance.BinaryTower.ProfileSix`;
generic declarations are used from the original. -/
set_option autoImplicit false


/-! # Actual S-integer witness periods satisfy Fourier separation

A lower bound on the sum of log norms suffices. The selected primes
and widths may vary with the field.
-/

noncomputable section
open NumberField NumberField.InfinitePlace
open scoped Classical BigOperators nonZeroDivisors
namespace UnitDistance.BinaryTower.ProfileSix

namespace Witness
variable {S : Type*} [Fintype S] (v : S → Place)

def periodRate (d : ℝ) :=
  (∑ s, (periodPower (v s):ℝ)*Real.log (residueCard (v s)))/d

end Witness

namespace SIntegerCRT
open UnitDistance.RelativeIdealCosets
variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] [Algebra.IsQuadraticExtension F K] [IsTotallyComplex K]
  {S : Type*} [Fintype S] {ι : K ≃ₐ[F] K}

theorem witnessPeriod_density (D : PrimePairFamily ι S) (v : S → Place)
    (hQ : ∀ s, (Ideal.absNorm (D.prime (s, false)).asIdeal : ℝ) = Witness.residueCard (v s))
    (n₀ : S → ℤ) :
    EuclideanIdeal.logarithmicIdealDensity K
      (SIntegerCRT.periodIdeal D.prime (witnessPeriodExponent v n₀)) = Witness.periodRate v (Module.finrank ℚ F) := by
  unfold EuclideanIdeal.logarithmicIdealDensity
  rw [witnessPeriod_norm D v hQ n₀, Real.log_inv, neg_neg,
    Real.log_prod (fun s _ => (pow_pos (zero_lt_one.trans (Witness.residueCard_gt_one (v s))) _).ne')]
  simp only [Real.log_pow]
  rw [NumberFieldAnalysis.nrComplexPlaces_eq_base_degree K F
    (Algebra.IsQuadraticExtension.finrank_eq_two F K)]
  rfl

/-- The reference-independent separation required by the actual Poisson count. -/
theorem witnessPeriod_fourier_separation (D : PrimePairFamily ι S) (v : S → Place)
    (hQ : ∀ s, (Ideal.absNorm (D.prime (s, false)).asIdeal : ℝ) = Witness.residueCard (v s))
    (hperiod : Analytic.Six.period ≤ BinaryTower.ProfileSix.Witness.periodRate v (Module.finrank ℚ F))
    (hdisc : EuclideanIdeal.logarithmicRootDiscriminant K ≤ Analytic.Six.ℓ)
    (n₀ : S → ℤ) :
    Real.log 2+2*Real.log 5+2 ≤
      105 * EuclideanIdeal.dualScale K (SIntegerCRT.periodIdeal D.prime (witnessPeriodExponent v n₀)) := by
  rw [EuclideanIdeal.dualScale_eq_two_mul_exp, witnessPeriod_density D v hQ n₀]
  have hl : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have he := Real.exp_le_exp.mpr (show Analytic.Six.period/2-Analytic.Six.ℓ ≤
    Witness.periodRate v (Module.finrank ℚ F)/2 - EuclideanIdeal.logarithmicRootDiscriminant K
      by linarith)
  linarith [Analytic.Six.fourier_gap]

end SIntegerCRT
end UnitDistance.BinaryTower.ProfileSix
