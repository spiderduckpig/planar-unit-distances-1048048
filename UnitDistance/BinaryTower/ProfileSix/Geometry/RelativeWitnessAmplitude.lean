-- Specialized from UnitDistance.MixedTower.Geometry.RelativeWitnessAmplitude (see lean/NOTICE).
-- Adapted from UnitDistance.Sqrt241.Geometry.RelativeWitnessAmplitude (see lean/NOTICE).
module

public import UnitDistance.RelativeWitnessAmplitude
public import UnitDistance.BinaryTower.ProfileSix.Geometry.RelativeArithmeticAmplitude
public import UnitDistance.BinaryTower.ProfileSix.Geometry.TensorFiniteFunctional
public import UnitDistance.BinaryTower.ProfileSix.Target
public import UnitDistance.BinaryTower.ProfileSix.Witness

@[expose] public section
set_option backward.privateInPublic true

/-! Copy of `UnitDistance.RelativeWitnessAmplitude` for the witness `UnitDistance.BinaryTower.ProfileSix.Witness`:
only its witness-dependent declarations, moved to `UnitDistance.BinaryTower.ProfileSix`;
generic declarations are used from the original. -/
set_option autoImplicit false


/-! # Exact arithmetic amplitude of the actual finite-shell witness -/

noncomputable section
open NumberField NumberField.InfinitePlace
namespace UnitDistance.BinaryTower.ProfileSix.RelativeUnits
open UnitDistance.NumberFieldAnalysis

variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] [Algebra.IsQuadraticExtension F K] [IsTotallyComplex K]
  {S : Type*} [Fintype S]

def _root_.UnitDistance.BinaryTower.ProfileSix.Witness.finiteRate
    (v : S → Place) (d : ℝ) := (∑ i, Witness.finiteLogFunctional (v i))/d

theorem witnessArithmeticAmplitude_eq_exp (hunr : FiniteUnramified F K)
    (ι : K ≃ₐ[F] K) (hι : ι ≠ 1) (hb : 0 < nrRealPlaces F)
    (v : S → Place)
    (ε : ℝ) :
    arithmeticAmplitude ι (Witness.tensorFiniteFunctional v) ε =
      Real.exp ((Module.finrank ℚ F:ℝ)*arithmeticRate F K (Witness.finiteRate v (Module.finrank ℚ F)) ε)/
        (2:ℝ)^(3+increment) := by
  rw [arithmeticAmplitude_eq_exp hunr ι hι hb (Witness.tensorFiniteFunctional_pos v),
    Witness.log_tensorFiniteFunctional, Witness.finiteRate]

end UnitDistance.BinaryTower.ProfileSix.RelativeUnits
