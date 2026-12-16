module

public import UnitDistance.MixedTower.Zeta.Completion
import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.CriticalLine
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Theorem
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Exists
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Theorem
import UnitDistance.CriticalPort.NumberTheory.ExtendedRiemannHypothesis.Comparison.UnboundedGain

public section
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-!
# The critical-line input to the degree-eighteen construction

As in UnitDistance.MixedTower.Reduction, instantiate the proof in openai/math,
lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean, then identify the
zeta functions. See third-party/openai-math for the revision, license and port.
Import only the zeta comparison from the earlier construction.
-/

open NumberField
namespace UnitDistance.BinaryTower

open OAI.NumberTheory.ExtendedRiemannHypothesis in
theorem online (K : Type) [Field K] [NumberField K] : Octic.Critical.OnLine K := by
  have h := critical_line_of_comparison Primes.primeTarget hasDigitPrimes
    arithmeticBound gainLowerBound
  obtain ⟨g,hd,h1,hg,hz⟩ := h K
  exact MixedTower.Zeta.online K hd h1 hg hz

end UnitDistance.BinaryTower
