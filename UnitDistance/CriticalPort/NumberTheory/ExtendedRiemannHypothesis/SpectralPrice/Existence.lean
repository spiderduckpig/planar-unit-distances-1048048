module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice.Laws
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Convexity
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy.Cost
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Entropy
public import UnitDistance.CriticalPort.NumberTheory.ExtendedRiemannHypothesis.TensorRate.FlatLaw
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Triangle
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.StrictComparison

-- Module adaptation of OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice.Existence. See lean/third-party/openai-math.
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true

/-!
# Unconditional spectral-space inputs

The tensor rate estimates imply all the spectral comparison laws.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

attribute [local instance] priceHull labelCopyBound

theorem spectralPrice : SpectralPrice where
  canon := priceCorrespondence
  world := priceHull
  placements := placementRules
  flat := flatLaw_of_jointConvexity jointConvexity triangleWidthLaw
  copy := entropyCopyLaw
  joint := jointConvexity
  triangle := triangleWidthLaw
  cloning := labelCopyBound
  widthScale := widthScale
  spectral := spectralComparison

end OAI.NumberTheory.ExtendedRiemannHypothesis
