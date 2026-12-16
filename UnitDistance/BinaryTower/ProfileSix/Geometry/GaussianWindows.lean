-- Specialized from UnitDistance.MixedTower.Geometry.GaussianWindows (see lean/NOTICE).
-- Adapted from UnitDistance.Sqrt241.Geometry.GaussianWindows (see lean/NOTICE).
module

public import UnitDistance.GaussianWindows
public import UnitDistance.BinaryTower.ProfileSix.Geometry.GaussianProfiles
public import UnitDistance.ProfileOverlap
public import UnitDistance.BinaryTower.ProfileSix.Target
public import UnitDistance.BinaryTower.ProfileSix.Witness

@[expose] public section
set_option backward.privateInPublic true

/-! Copy of `UnitDistance.GaussianWindows` for the witness `UnitDistance.BinaryTower.ProfileSix.Witness`:
only its witness-dependent declarations, moved to `UnitDistance.BinaryTower.ProfileSix`;
generic declarations are used from the original. -/
set_option autoImplicit false


/-! # Compact windows of the actual angular Gaussian profile -/

namespace UnitDistance.BinaryTower.ProfileSix


namespace Witness

/-- The actual compact-coordinate logarithmic profile energy is quadratic. -/
theorem compactProfile_energy (z : ℂ) :
    -Real.log (compactProfile z) = (2*compactDelta)*‖z‖^2 := by
  rw [compactProfile_gaussian, complexGaussian, Real.log_exp]
  ring

theorem compactProfile_energy_nonneg (z : ℂ) : 0 ≤ -Real.log (compactProfile z) := by
  rw [compactProfile_energy]
  exact mul_nonneg (mul_nonneg (by norm_num) compactDelta_pos.le) (sq_nonneg _)

theorem isCompact_compactProfile_energyWindow (T : ℝ) :
    IsCompact (energyWindow (fun z : ℂ => -Real.log (compactProfile z)) T) := by
  have he : (fun z : ℂ => -Real.log (compactProfile z)) =
      (fun z : ℂ => (2*compactDelta)*‖z‖^2) := funext compactProfile_energy
  rw [he]
  exact isCompact_quadratic_energyWindow (mul_pos (by norm_num) compactDelta_pos) T

end Witness
end UnitDistance.BinaryTower.ProfileSix
