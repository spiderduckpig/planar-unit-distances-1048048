-- Specialized from UnitDistance.MixedTower.Overlap.Base (see lean/NOTICE).
module

public import UnitDistance.BinaryTower.Profile.Numerics.PairMassNormalization
public import UnitDistance.BinaryTower.Profile.Geometry.StudentMoments
public import UnitDistance.PairOverlapCoarseLower
public import UnitDistance.Sqrt241.Numerics.RatLog

@[expose] public section
set_option autoImplicit false

/-!
# A cubic polynomial in square roots of the Student coordinates

The new coefficients are expressed in the power basis. Each increase
in monomial degree increases the corresponding Student exponent by 1/2.
See lean/NOTICE for the original integral argument.
-/

namespace UnitDistance.BinaryTower.Profile.Witness

export UnitDistance.BinaryTower.Profile.Witness.Bounds (studentCoordinate pairArchScale pairArchScale_pos
  pairOverlapNormalizedLower)

def pairOverlapPowerCoefficient : Fin 4 → Fin 4 → ℚ := ![
  ![1, 45430599/10000000, -16082463/10000000, 688693/200000],
  ![45430599/10000000, -28701711/10000000, 9633447/1250000, -76009773/10000000],
  ![-16082463/10000000, 9633447/1250000, -74773611/5000000, 81458151/10000000],
  ![688693/200000, -76009773/10000000, 81458151/10000000, -32013677/10000000]]

theorem polynomial_eq_pairOverlapPowerBasis (t u : ℝ) :
    polynomial t u =
      ∑ i : Fin 4, ∑ j : Fin 4,
        (pairOverlapPowerCoefficient i j : ℝ) * t ^ (i : ℕ) * u ^ (j : ℕ) := by
  norm_num [polynomial, bernstein3, bernsteinCoefficients,
    pairOverlapPowerCoefficient, Fin.sum_univ_succ, Nat.choose]
  ring

end UnitDistance.BinaryTower.Profile.Witness
