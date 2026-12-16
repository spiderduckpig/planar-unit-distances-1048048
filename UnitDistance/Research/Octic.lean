module

public import UnitDistance.Research.Benchmark

@[expose] public section

/-!
# Arithmetic in the 2026-12-13 octic tower draft

See `research/ideas/octic-tower.md`, §§4 and 8. This file checks rational
comparisons. The field construction, analytic input and geometric transfer
are separate mathematical arguments in the manuscript.
-/
namespace UnitDistance.Research.Octic

/-- Sequence exponent in Theorem 1 of the December 13 draft. -/
def exponent20261213 : ℚ := 10437 / 10000

theorem comparison :
    chenWangExponent < chenWangRootUpper ∧
    chenWangRootUpper < 104319019967 / 100000000000 ∧
    exponent20261213 - 104319019967 / 100000000000 =
      50980033 / 100000000000 ∧
    10435 / 10000 < exponent20261213 := by decide +kernel

/-- The length-three local polynomial in Proposition 4. -/
def dyadic (t : ℚ) : ℚ := (1 + t)^5 * (1 + t^2)^5 * (1 + t^3)^4

def fox (t h : ℚ) : ℚ :=
  1 - 12*t + 7 * (2*t - 1 + 1/(1+t)^2) + 3*t^2/(1+t) + 2 * (5*t - 1 + 1/h)

theorem negative :
    let t : ℚ := 187 / 1000
    0 < t ∧ t < 1 ∧ fox t (dyadic t) < -3115 / 1000000 := by decide +kernel

theorem length_two_control :
    let t : ℚ := 187 / 1000
    15 / 1000 < fox t ((1 + t)^5 * (1 + t^2)^5) := by decide +kernel

/-- The last numerical implication of Lemma 7, using the printed bounds. -/
theorem analytic_arithmetic :
    let D : ℚ := (766820 + 266048 + 21129 + 2074) / 1000000000
    let V : ℚ := 16479 / 1000000
    let W : ℚ := (2863485 / 1000000000 + 1/4096 + V*469/4096 + D) / (1 - V)
    W < 6153/1000000 ∧ ((616/100)/4096 + W)/8 < 96/100000 := by decide +kernel

end UnitDistance.Research.Octic
