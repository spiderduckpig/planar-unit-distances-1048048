module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Spec
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Bound
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistMain
public import UnitDistance.CriticalPort.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.CapacityMain
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.FitUnfoldProof
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.FitAddProof
public import UnitDistance.CriticalPort.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.MeanWidth
public import UnitDistance.CriticalPort.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice.Existence

-- Module adaptation of OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Main. See lean/third-party/openai-math.
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true

/-!
# The mirror bound

Unconditional synthesis.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

open scoped OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice

theorem mirrorBound : MirrorBound := by
  have := OAI.NumberTheory.ExtendedRiemannHypothesis.spectralPrice
  have := widLaw_of_rates SpectralPrice.triangle SpectralPrice.flat
  exact @mirrorBound_of _ _ unfold_pages
    (Twist.statement SpectralPrice.copy (Capacity.controlledVectors add_point))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
