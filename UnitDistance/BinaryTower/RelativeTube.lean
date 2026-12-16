module

public import UnitDistance.StudentComplexEstimate
public import UnitDistance.BinaryTower.ProfileSix.Geometry.StudentProfiles

@[expose] public section

/-!
# A relative perturbation bound for the cubic Bernstein patch

For a displacement bounded by a fixed fraction of the argument, retain
the powers of the argument in the Taylor estimate. Multiplying them
into the smaller Bernstein bases returns an expansion in the original
basis, so there are just sixteen relative inequalities to check.
-/
namespace UnitDistance.BinaryTower.ProfileSix.Witness
open UnitDistance.BernsteinTube
open Finset
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 90000
noncomputable section

def changeAt {R : Type} [CommRing R] (B : ℕ → ℕ → R) (x y : R) (i j : ℕ) :=
  ∑ r ∈ range (i+1), ∑ s ∈ range (j+1), if r+s=0 then 0 else
    (i.choose r : R)*(j.choose s : R)*difference B r s (i-r) (j-s)*x^r*y^s

theorem relative_identity {R : Type} [CommRing R] (B : ℕ → ℕ → R) (t u x y : R) :
    patch B (t+t*x) (u+u*y) - patch B t u = patch (changeAt B x y) t u := by
  norm_num [patch,changeAt,difference,basis,sum_range_succ,Nat.choose]
  ring

def bernsteinCoefficientNat (i j : ℕ) : ℚ :=
  if hi : i < 4 then if hj : j < 4 then bernsteinCoefficients ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0

def fourierTubeWidth : ℚ := 1/7
def fourierTubeOmega : ℚ := 1/6
def fourierTubeLoss : ℚ := 1/3
theorem fourierTubeOmega_eq : fourierTubeOmega = 1/6 := rfl
theorem fourierTubeLoss_lt : fourierTubeLoss < 3/5 := by decide +kernel
theorem fourierTubeLoss_nonneg : 0 ≤ fourierTubeLoss := by decide +kernel

def relativeBound (i j : ℕ) : ℚ :=
  ∑ r ∈ range (i+1), ∑ s ∈ range (j+1), if r+s=0 then 0 else
    (i.choose r : ℚ)*(j.choose s : ℚ)*|difference bernsteinCoefficientNat r s (i-r) (j-s)| *
      fourierTubeOmega^r*fourierTubeOmega^s

theorem relative_certificate : ∀ i j : Fin 4,
    relativeBound i j ≤ fourierTubeLoss * bernsteinCoefficientNat i j :=
  by decide +kernel

end
end UnitDistance.BinaryTower.ProfileSix.Witness
