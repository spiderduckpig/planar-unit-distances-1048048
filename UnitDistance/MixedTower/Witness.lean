-- Adapted from UnitDistance.Sqrt241.Witness (see lean/NOTICE).
module

public import UnitDistance.MixedTower.Target
public import UnitDistance.LocalShells
public import UnitDistance.MixedTower.FiniteCertificates.Matrices
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
set_option backward.privateInPublic true


/-!
# An alternative certificate for the octic tower

Use primes over 3, 5, 7 and 2. Evaluate a positive cubic Bernstein polynomial
at the square roots of the two radial coordinates. Widening
the complex tube and taking a flatter compact Gaussian allow a shorter finite
period. The signature bound only uses a family of 67108864 separated embeddings.
-/

noncomputable section
open scoped BigOperators
open MeasureTheory
namespace UnitDistance.MixedTower.Witness

/-- The radial exponent `s` of the pair profile. -/
def s : ℝ := (22855643 : ℝ) / 20000000
/-- The optimized radial scale for this certificate. -/
def a : ℝ := (1 : ℝ) / 21728
/-- The mass exponent `p = 2/(1+δ)`, `δ = increment`. -/
def p : ℝ := 2 / (1 + increment)
/-- Half the Gaussian parameter, chosen independently of the target exponent. -/
def compactDelta : ℝ := 1 / 200
theorem compactDelta_pos : 0 < compactDelta := by norm_num [compactDelta]
def aCompact : ℝ := 2 * p * compactDelta
/-- The strict upper bound used in the relative residue argument. -/
def ceiling : ℝ := 3044353 / 1000000000
/-- The lower bound `(1 - 2⁻²⁶)/2` for the complex-place proportion `θ` of the fixed
field of a complex conjugation with index at least `2^26`. -/
def thetaMin : ℝ := 67108863 / 134217728
/-- The concentration parameter `ε = 10⁻¹²` (the margin is used after a loss `4ε`). -/
def epsilon : ℝ := 1 / 1000000000000
/-- Log root discriminant bound of the ambient Galois field. -/
def ambientLog : ℝ :=
  Real.log 2916000000 / 8 + Real.log 15 / 8 + 4431/2048 * Real.log 2

/-- Savings from the selected 257 in 16384 at the two quaternionic places. -/
def logRD : ℝ := ambientLog - 1285 * Real.log 2 / 33554432

/-- Symmetric coefficients for the square-root substitution. -/
def bernsteinCoefficients : Fin 4 → Fin 4 → ℚ :=
  ![![(10000000 / 10000000 : ℚ), (25143533 / 10000000 : ℚ), (34926245 / 10000000 : ℚ), (73782786 / 10000000 : ℚ)],
    ![(25143533 / 10000000 : ℚ), (37097987 / 10000000 : ℚ), (52254684 / 10000000 : ℚ), (79711683 / 10000000 : ℚ)],
    ![(34926245 / 10000000 : ℚ), (52254684 / 10000000 : ℚ), (64732072 / 10000000 : ℚ), (83272594 / 10000000 : ℚ)],
    ![(73782786 / 10000000 : ℚ), (79711683 / 10000000 : ℚ), (83272594 / 10000000 : ℚ), (92334870 / 10000000 : ℚ)]]

/-- The cubic Bernstein basis polynomial `C(3,i) tⁱ (1-t)^(3-i)`. -/
def bernstein3 (i : Fin 4) (t : ℝ) : ℝ :=
  (Nat.choose 3 i : ℝ) * t ^ (i : ℕ) * (1-t) ^ (3 - (i : ℕ))

/-- The Bernstein polynomial `P(t,u) = Σ c_ij B_i(t) B_j(u)` of the pair profile. -/
def polynomial (t u : ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, (bernsteinCoefficients i j : ℝ) *
    bernstein3 i t * bernstein3 j u

/-- The Gaussian profile `exp(-aCompact ‖z‖²/p)` at the compact places. -/
def compactProfile (z : ℂ) : ℝ := Real.exp (-aCompact * ‖z‖^2 / p)

/-- The pair profile `t^s u^s P(√t,√u)` with `t = (1 + a‖z₁‖²)⁻¹`, `u = (1 + a‖z₂‖²)⁻¹`. -/
def pairProfile (z : ℂ × ℂ) : ℝ :=
  let t := (1 + a * ‖z.1‖^2)⁻¹
  let u := (1 + a * ‖z.2‖^2)⁻¹
  t ^ s * u ^ s * polynomial (Real.sqrt t) (Real.sqrt u)

/-- The `L^p` mass `∫ compactProfile^p` of the compact-place profile. -/
def compactMass : ℝ := ∫ z : ℂ, compactProfile z ^ p

/-- The overlap `∫ compactProfile(z) compactProfile(z+1)` of the compact-place profile. -/
def compactOverlap : ℝ := ∫ z : ℂ, compactProfile z * compactProfile (z + 1)

/-- The `L^p` mass `∫ pairProfile^p` of the pair profile over `ℂ × ℂ`. -/
def pairMass : ℝ := ∫ z : ℂ × ℂ, pairProfile z ^ p

/-- The overlap of the pair profile with its shifts by `(eᵘ, e⁻ᵘ)`, integrated over `u ∈ ℝ`. -/
def pairOverlap : ℝ :=
  ∫ u : ℝ, ∫ z : ℂ × ℂ, pairProfile z *
    pairProfile (z.1 + (Real.exp u : ℂ), z.2 + (Real.exp (-u) : ℂ))

/-- The compact-place functional `log compactOverlap - (1+δ) log compactMass`. -/
def JCompact : ℝ := Real.log compactOverlap - (1+increment) * Real.log compactMass

/-- The pair functional `log pairOverlap - (1+δ) log pairMass`. -/
def JPair : ℝ := Real.log pairOverlap - (1+increment) * Real.log pairMass

/-- Absolute splitting data and widths of the finite shell profiles. -/
def primes : Fin 4 → ℕ := ![3, 5, 7, 2]
/-- Inverse of the selected prime density divided by residue degree.
The lower bound at 2 is (5 + 257/16384)/32768. -/
def effectiveIndex : Fin 4 → ℝ := ![8, 8, 1, 67108864/82177]
def residueDegree : Fin 4 → ℕ := ![4, 2, 4, 8]
def periodPower : Fin 4 → ℕ := ![4, 6, 2, 3]
/-- The residue field size `q = p^f` at the witness prime `v`. -/
def residueCard (v : Fin 4) : ℝ := (primes v : ℝ) ^ residueDegree v

/-- The mass of the coupled matrix on the two shell coordinates. -/
def finiteLp (v : Fin 4) : ℝ :=
  ∑ i : Fin 6, ∑ j : Fin 6,
    Local.shellMass (residueCard v) i * Local.shellMass (residueCard v) j *
      (shellWeights v i j : ℝ) ^ p

/-- The quadratic form for reciprocal translations of the coupled profile. -/
def finiteEnergy (v : Fin 4) : ℝ :=
  ∑ i : Fin 6, ∑ j : Fin 6, ∑ r : Fin 6, ∑ t : Fin 6,
    (shellWeights v i j : ℝ) *
      Local.shellKernel (residueCard v) (periodPower v) i j r t * (shellWeights v r t : ℝ)

/-- Both the mass and the overlap contain the common period factor. -/
def finiteLogFunctional (v : Fin 4) : ℝ :=
  -increment * periodPower v * Real.log (residueCard v) +
    Real.log (finiteEnergy v) - (1+increment) * Real.log (finiteLp v)

/-- The finite-place profit `Σ_v finiteLogFunctional v / (e_v f_v)`. -/
def finiteProfit : ℝ :=
  ∑ v : Fin 4, finiteLogFunctional v / (effectiveIndex v * residueDegree v)

/-- The margin of the construction at complex-place proportion `θ`. -/
def margin (θ : ℝ) : ℝ :=
  finiteProfit - (1/2-increment)*logRD - ceiling + (1-increment)*Real.log 2 +
    (1-θ)*Real.log Real.pi + (1-2*θ)*JCompact + θ*JPair

/-- `p (1 + δ) = 2`. -/
theorem p_mul_exponent : p * (1+increment) = 2 := by
  unfold p
  field_simp [ne_of_gt (show 0 < 1+increment by linarith [increment_pos])]

/-- The beta exponent `q = s p - 1` of the pair mass. -/
theorem pair_exponent_gap : s * p - 1 = 1240739546 / 1044824754 := by
  norm_num [s, p, increment]

/-- Positivity of the profile parameters and `0 < thetaMin < 1/2`. -/
theorem witness_basic : 0 < s ∧ 0 < a ∧ 0 < p ∧ 0 < epsilon ∧
    0 < thetaMin ∧ thetaMin < 1/2 := by
  norm_num [s, a, p, epsilon, thetaMin, increment]

/-- The Bernstein coefficients are positive. -/
theorem bernsteinCoefficients_pos (i j : Fin 4) : 0 < bernsteinCoefficients i j := by
  fin_cases i <;> fin_cases j <;> norm_num [bernsteinCoefficients]

/-- The shell weights are positive. -/
theorem shellWeights_pos : ∀ (v : Fin 4) (i j : Fin 6), 0 < shellWeights v i j := by
  decide +kernel

end UnitDistance.MixedTower.Witness
