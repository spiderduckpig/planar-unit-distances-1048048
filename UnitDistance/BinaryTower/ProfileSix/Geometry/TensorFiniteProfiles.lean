-- Specialized from UnitDistance.MixedTower.Geometry.TensorFiniteProfiles (see lean/NOTICE).
-- Adapted from UnitDistance.Sqrt241.Geometry.TensorFiniteProfiles (see lean/NOTICE).
module

public import UnitDistance.TensorFiniteProfiles
public import UnitDistance.BinaryTower.ProfileSix.Geometry.Balls
public import UnitDistance.LocalRegularity
public import Mathlib.MeasureTheory.Integral.Pi
public import UnitDistance.BinaryTower.ProfileSix.Witness

@[expose] public section
set_option backward.privateInPublic true

/-! Copy of `UnitDistance.TensorFiniteProfiles` for the witness `UnitDistance.BinaryTower.ProfileSix.Witness`:
only its witness-dependent declarations, moved to `UnitDistance.BinaryTower.ProfileSix`;
generic declarations are used from the original. -/
set_option autoImplicit false


/-!
# Actual finite tensor witness profiles

The finite profile is the literal product of the published local shell
profiles. Its p-power is integrable with exactly the displayed product
mass, and its fixed additive period is independent of the shell support.
-/

noncomputable section
open MeasureTheory
open scoped Classical BigOperators ENNReal
namespace UnitDistance.BinaryTower.ProfileSix

namespace Local.BallSystem
variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]
  {μ : Measure G} [SFinite μ] {Q : ℝ} (B : Local.BallSystem G μ Q)


end Local.BallSystem

namespace Witness

section LocalProfile
variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]
  {μ : Measure G} (v : Place) (B : Local.BallSystem G μ (residueCard v))

theorem localShellProfile_nonneg (x : G × G) : 0 ≤ localShellProfile v B x :=
  B.shellProfile_nonneg _ _ _ (fun ij _ =>
    shellWeightNat_nonneg v ij) x

theorem localShellProfile_measurable : Measurable (localShellProfile v B) :=
  B.shellProfile_measurable _ _ _

theorem localShellProfile_rpow_integrable [SFinite μ] :
    Integrable (fun x => localShellProfile v B x^p) (μ.prod μ) :=
  B.shellProfile_rpow_integrable (zero_lt_one.trans (residueCard_gt_one v)) _ _ _
    witness_basic.2.2.1.ne'


end LocalProfile

variable {ι : Type*} [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, MeasurableSpace (G i)]
  (v : ι → Place) (μ : (i : ι) → Measure (G i))
  (B : (i : ι) → Local.BallSystem (G i) (μ i) (residueCard (v i)))

/-- The actual product of the finite local witness profiles. -/
def tensorFiniteProfile (x : (i : ι) → G i × G i) : ℝ :=
  ∏ i, localShellProfile (v i) (B i) (x i)

/-- The actual local p-weight used in the S-integer weighted count. -/
def tensorFiniteWeight (x : (i : ι) → G i × G i) : ℝ :=
  ∏ i, localShellProfile (v i) (B i) (x i)^p

/-- The product of the exact local p-masses. -/
def tensorFiniteMass : ℝ := ∏ i, residueCard (v i)^periodPower (v i)*finiteLp (v i)

theorem tensorFiniteMass_pos : 0 < tensorFiniteMass v := by
  unfold tensorFiniteMass
  exact Finset.prod_pos (fun i _ => mul_pos
    (pow_pos (zero_lt_one.trans (residueCard_gt_one (v i))) _)
    (finiteLp_pos (v i)))


/-- The literal product weight is exactly the p-power of the actual product profile. -/
theorem tensorFiniteWeight_eq_rpow (x : (i : ι) → G i × G i) :
    tensorFiniteWeight v μ B x = tensorFiniteProfile v μ B x^p :=
  Real.finsetProd_rpow Finset.univ (fun i => localShellProfile (v i) (B i) (x i))
    (fun i _ => localShellProfile_nonneg (v i) (B i) (x i)) p

theorem tensorFiniteProfile_measurable : Measurable (tensorFiniteProfile v μ B) := by
  unfold tensorFiniteProfile
  exact Finset.measurable_prod _ (fun i _ =>
    (localShellProfile_measurable (v i) (B i)).comp (measurable_pi_apply i))


theorem tensorFiniteWeight_integrable [∀ i, SigmaFinite (μ i)] :
    Integrable (tensorFiniteWeight v μ B) (Measure.pi (fun i => (μ i).prod (μ i))) :=
  Integrable.fintype_prod_dep (fun i => localShellProfile_rpow_integrable (v i) (B i))

theorem tensorFiniteWeight_integral [∀ i, SigmaFinite (μ i)] :
    (∫ x, tensorFiniteWeight v μ B x ∂Measure.pi (fun i => (μ i).prod (μ i))) =
      tensorFiniteMass v := by
  change (∫ x, ∏ i, localShellProfile (v i) (B i) (x i)^p
    ∂Measure.pi (fun i => (μ i).prod (μ i))) = _
  simpa only [localShellProfile_moment, tensorFiniteMass] using
    (integral_fintype_prod_eq_prod (μ := fun i => (μ i).prod (μ i))
      (fun i x => localShellProfile (v i) (B i) x^p))


end Witness
end UnitDistance.BinaryTower.ProfileSix
