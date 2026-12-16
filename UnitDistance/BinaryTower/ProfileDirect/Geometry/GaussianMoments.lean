-- Specialized from UnitDistance.MixedTower.Geometry.GaussianMoments (see lean/NOTICE).
-- Adapted from UnitDistance.Sqrt241.Geometry.GaussianMoments (see lean/NOTICE).
module

public import UnitDistance.GaussianMoments
public import UnitDistance.BinaryTower.ProfileDirect.Geometry.GaussianProfiles
public import UnitDistance.EnergyWindow
public import UnitDistance.BinaryTower.ProfileDirect.Target
public import UnitDistance.BinaryTower.ProfileDirect.Witness

@[expose] public section
set_option backward.privateInPublic true

/-! Copy of `UnitDistance.GaussianMoments` for the witness `UnitDistance.BinaryTower.ProfileDirect.Witness`:
only its witness-dependent declarations, moved to `UnitDistance.BinaryTower.ProfileDirect`;
generic declarations are used from the original. -/
set_option autoImplicit false


/-! # Finite endpoint second moments for the actual compact Gaussian profile -/

open MeasureTheory
open scoped ENNReal

namespace UnitDistance.BinaryTower.ProfileDirect


namespace Witness

theorem compact_endpoint_memLp :
    let E := fun z : ℂ => -Real.log (compactProfile z)
    let μ := overlapLaw (volume : Measure ℂ) E (fun z => E (z+1)) compactOverlap
    MemLp E 2 μ ∧ MemLp (fun z => E (z+1)) 2 μ := by
  have heq : (fun z : ℂ => -Real.log (compactProfile z)) =
      (fun z : ℂ => (2*compactDelta)*‖z‖^2) := by
    funext z
    rw [compactProfile_gaussian, complexGaussian, Real.log_exp]
    ring
  dsimp only
  simp_rw [show ∀ z, -Real.log (compactProfile z) = (2*compactDelta)*‖z‖^2
    from fun z => congrFun heq z]
  exact gaussian_endpoint_memLp (b := 2*compactDelta) (Z := compactOverlap)
    (mul_pos (by norm_num) compactDelta_pos) compactOverlap_pos

end Witness

end UnitDistance.BinaryTower.ProfileDirect
