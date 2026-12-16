-- Specialized from UnitDistance.MixedTower.Overlap.Base (see lean/NOTICE).
module

public import UnitDistance.BinaryTower.ProfileDirect.Numerics.PairMassNormalization
public import UnitDistance.BinaryTower.ProfileDirect.Geometry.StudentMoments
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

namespace UnitDistance.BinaryTower.ProfileDirect.Witness

export UnitDistance.BinaryTower.ProfileDirect.Witness.Bounds (studentCoordinate pairArchScale pairArchScale_pos
  pairOverlapNormalizedLower)

def pairOverlapPowerCoefficient : Fin 4 → Fin 4 → ℚ := ![
  ![1, 20283/4000, -41073/20000, 485183/100000],
  ![20283/4000, -143613/100000, 332451/50000, -373623/50000],
  ![-41073/20000, 332451/50000, -1018611/100000, 422211/100000],
  ![485183/100000, -373623/50000, 422211/100000, -1461/10000]]

theorem polynomial_eq_pairOverlapPowerBasis (t u : ℝ) :
    polynomial t u =
      ∑ i : Fin 4, ∑ j : Fin 4,
        (pairOverlapPowerCoefficient i j : ℝ) * t ^ (i : ℕ) * u ^ (j : ℕ) := by
  norm_num [polynomial, bernstein3, bernsteinCoefficients,
    pairOverlapPowerCoefficient, Fin.sum_univ_succ, Nat.choose]
  ring

end UnitDistance.BinaryTower.ProfileDirect.Witness
