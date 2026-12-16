-- Specialized from UnitDistance.MixedTower.Geometry.GaussianProfiles (see lean/NOTICE).
-- Adapted from UnitDistance.Sqrt241.Geometry.GaussianProfiles (see lean/NOTICE).
module

public import UnitDistance.GaussianProfiles
public import UnitDistance.BinaryTower.ProfileDirect.Witness
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import UnitDistance.BinaryTower.ProfileDirect.Target

@[expose] public section
set_option backward.privateInPublic true

/-! Copy of `UnitDistance.GaussianProfiles` for the witness `UnitDistance.BinaryTower.ProfileDirect.Witness`:
only its witness-dependent declarations, moved to `UnitDistance.BinaryTower.ProfileDirect`;
generic declarations are used from the original. -/
set_option autoImplicit false


/-!
# Actual Gaussian compact-place integrals

All integrals use ordinary Lebesgue measure on the complex plane. Completing
the square computes the displacement-one overlap and proves its integrability.
The final identities specialize to the independently defined published witness.
-/

open MeasureTheory

namespace UnitDistance.BinaryTower.ProfileDirect


namespace Witness

theorem compactProfile_gaussian (z : ℂ) : compactProfile z = complexGaussian (2*compactDelta) z := by
  simp only [compactProfile, aCompact, complexGaussian]
  congr 1
  have hp : p ≠ 0 := ne_of_gt witness_basic.2.2.1
  field_simp

theorem compactMass_integrable : Integrable (fun z : ℂ => compactProfile z ^ p) := by
  simp_rw [compactProfile_gaussian]
  exact complexGaussian_moment_integrable (by positivity [compactDelta_pos]) witness_basic.2.2.1

theorem compactOverlap_integrable :
    Integrable (fun z : ℂ => compactProfile z * compactProfile (z+1)) := by
  simp_rw [compactProfile_gaussian]
  exact complexGaussian_overlap_integrable (by positivity [compactDelta_pos])

theorem compactMass_eq : compactMass = Real.pi / (2*compactDelta*p) := by
  simp only [compactMass, compactProfile_gaussian]
  exact complexGaussian_moment (by positivity [compactDelta_pos]) witness_basic.2.2.1

theorem compactOverlap_eq : compactOverlap = Real.exp (-compactDelta) * (Real.pi/(4*compactDelta)) := by
  simp only [compactOverlap, compactProfile_gaussian]
  rw [complexGaussian_overlap (by positivity [compactDelta_pos])]
  congr 1 <;> congr 1 <;> ring

theorem compactMass_pos : 0 < compactMass := by
  rw [compactMass_eq]
  positivity [compactDelta_pos, witness_basic.2.2.1]

theorem compactOverlap_pos : 0 < compactOverlap := by
  rw [compactOverlap_eq]
  positivity [compactDelta_pos, Real.pi_pos]


end Witness

end UnitDistance.BinaryTower.ProfileDirect
