-- Adapted from UnitDistance.Sqrt241.Witness (see lean/NOTICE).
module

public import UnitDistance.Octic.Target
public import UnitDistance.LocalShells
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
set_option backward.privateInPublic true


/-!
# An alternative certificate for the octic tower

Use primes over 3, 5, 7 and 2. We retain the Bernstein polynomial
of UnitDistance.Witness with a new radial scale and beta exponent. Widening
the complex tube and taking a flatter compact Gaussian allow a shorter finite
period. The signature bound only uses a centralizer index of 1048576.
-/

noncomputable section
open scoped BigOperators
open MeasureTheory
namespace UnitDistance.Octic.Witness

/-- The radial exponent `s` of the pair profile (the manuscript's value). -/
def s : ℝ := (22920117 : ℝ) / 20000000
/-- The optimized radial scale for this certificate. -/
def a : ℝ := (1 : ℝ) / 43600
/-- The mass exponent `p = 2/(1+δ)`, `δ = increment`. -/
def p : ℝ := 2 / (1 + increment)
/-- Half the Gaussian parameter, chosen independently of the target exponent. -/
def compactDelta : ℝ := 1 / 200
theorem compactDelta_pos : 0 < compactDelta := by norm_num [compactDelta]
def aCompact : ℝ := 2 * p * compactDelta
/-- The strict upper bound used in the relative residue argument. -/
def ceiling : ℝ := 198665 / 10000000
/-- The lower bound `(1 - 2⁻²⁰)/2` for the complex-place proportion `θ` of the fixed
field of a complex conjugation with centralizer index at least `2^20`. -/
def thetaMin : ℝ := 1048575 / 2097152
/-- The concentration parameter `ε = 10⁻⁹` (the margin is used after a loss `4ε`). -/
def epsilon : ℝ := 1 / 1000000000
/-- Root discriminant budget of the octic tower in logarithmic units. -/
def logRD : ℝ :=
  Real.log 5955980625 / 8 + Real.log 15 / 4 + 2 * (1 - 1/256) * Real.log 2

/-- The manuscript's Bernstein matrix, unchanged. -/
def bernsteinCoefficients : Fin 4 → Fin 4 → ℚ :=
  ![![(1 / 1 : ℚ), (24129438977 / 10000000000 : ℚ), (2772179921 / 1000000000 : ℚ), (66857798061 / 10000000000 : ℚ)], ![(24129438977 / 10000000000 : ℚ), (2408311493 / 625000000 : ℚ), (46371750119 / 10000000000 : ℚ), (81307168183 / 10000000000 : ℚ)], ![(2772179921 / 1000000000 : ℚ), (46371750119 / 10000000000 : ℚ), (13657239771 / 2500000000 : ℚ), (23878161897 / 2500000000 : ℚ)], ![(66857798061 / 10000000000 : ℚ), (81307168183 / 10000000000 : ℚ), (23878161897 / 2500000000 : ℚ), (13865943061 / 1000000000 : ℚ)]]

/-- The cubic Bernstein basis polynomial `C(3,i) tⁱ (1-t)^(3-i)`. -/
def bernstein3 (i : Fin 4) (t : ℝ) : ℝ :=
  (Nat.choose 3 i : ℝ) * t ^ (i : ℕ) * (1-t) ^ (3 - (i : ℕ))

/-- The Bernstein polynomial `P(t,u) = Σ c_ij B_i(t) B_j(u)` of the pair profile. -/
def polynomial (t u : ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, (bernsteinCoefficients i j : ℝ) *
    bernstein3 i t * bernstein3 j u

/-- The Gaussian profile `exp(-aCompact ‖z‖²/p)` at the compact places. -/
def compactProfile (z : ℂ) : ℝ := Real.exp (-aCompact * ‖z‖^2 / p)

/-- The pair profile `t^s u^s P(t,u)` with `t = (1 + a‖z₁‖²)⁻¹`, `u = (1 + a‖z₂‖²)⁻¹`. -/
def pairProfile (z : ℂ × ℂ) : ℝ :=
  let t := (1 + a * ‖z.1‖^2)⁻¹
  let u := (1 + a * ‖z.2‖^2)⁻¹
  t ^ s * u ^ s * polynomial t u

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

/-- Absolute splitting and shell data from certificates/finite-witness-octic.json. -/
def primes : Fin 4 → ℕ := ![3, 5, 7, 2]
def ramification : Fin 4 → ℕ := ![4, 4, 4, 256]
def residueDegree : Fin 4 → ℕ := ![2, 2, 4, 16]
def periodPower : Fin 4 → ℕ := ![9, 6, 2, 1]
def shellWeights : Fin 4 → Fin 6 → ℚ :=
  ![![(1 / 1 : ℚ), (792099 / 10000000 : ℚ), (314083 / 50000000 : ℚ), (507967 / 1000000000 : ℚ), (104423 / 2500000000 : ℚ), (69311 / 20000000000 : ℚ)], ![(1 / 1 : ℚ), (52423 / 2000000 : ℚ), (664263 / 1000000000 : ℚ), (10813 / 625000000 : ℚ), (231263 / 500000000000 : ℚ), (1577 / 125000000000 : ℚ)], ![(1 / 1 : ℚ), (96067 / 500000000 : ℚ), (1 / 1000000000000000000 : ℚ), (1 / 1000000000000000000 : ℚ), (1 / 1000000000000000000 : ℚ), (1 / 1000000000000000000 : ℚ)], ![(1 / 1 : ℚ), (611053 / 100000000000 : ℚ), (1 / 10^48 : ℚ), (1 / 10^48 : ℚ), (1 / 10^48 : ℚ), (1 / 10^48 : ℚ)]]

/-- The residue field size `q = p^f` at the witness prime `v`. -/
def residueCard (v : Fin 4) : ℝ := (primes v : ℝ) ^ residueDegree v

/-- The `L^p` mass `Σᵢ shellMassᵢ · wᵢ^p` of the shell function at `v`. -/
def finiteLp (v : Fin 4) : ℝ :=
  ∑ i : Fin 6, Local.shellMass (residueCard v) i * (shellWeights v i : ℝ) ^ p

/-- The `L²` mass `Σᵢ shellMassᵢ · wᵢ²` of the shell function at `v`. -/
def finiteSecond (v : Fin 4) : ℝ :=
  ∑ i : Fin 6, Local.shellMass (residueCard v) i * (shellWeights v i : ℝ) ^ 2

/-- The transition form `Σᵢⱼ wᵢ Dᵢⱼ wⱼ` of the shell function at `v`. -/
def finiteTransition (v : Fin 4) : ℝ :=
  ∑ i : Fin 6, ∑ j : Fin 6,
    (shellWeights v i : ℝ) * Local.shellD (residueCard v) i j * (shellWeights v j : ℝ)

/-- The local functional at `v`: `-δ k log q + log((k+1) S² + 2 S T) - 2(1+δ) log Lₚ`
with `S = finiteSecond v`, `T = finiteTransition v`, `Lₚ = finiteLp v`. -/
def finiteLogFunctional (v : Fin 4) : ℝ :=
  -increment * periodPower v * Real.log (residueCard v) +
    Real.log (((periodPower v : ℝ)+1) * finiteSecond v ^ 2 +
      2 * finiteSecond v * finiteTransition v) -
    2 * (1+increment) * Real.log (finiteLp v)

/-- The finite-place profit `Σ_v finiteLogFunctional v / (e_v f_v)`. -/
def finiteProfit : ℝ :=
  ∑ v : Fin 4, finiteLogFunctional v / (ramification v * residueDegree v)

/-- The margin of the construction at complex-place proportion `θ`. -/
def margin (θ : ℝ) : ℝ :=
  finiteProfit - (1/2-increment)*logRD - ceiling + (1-increment)*Real.log 2 +
    (1-θ)*Real.log Real.pi + (1-2*θ)*JCompact + θ*JPair

/-- `p (1 + δ) = 2`. -/
theorem p_mul_exponent : p * (1+increment) = 2 := by
  unfold p
  field_simp [ne_of_gt (show 0 < 1+increment by linarith [increment_pos])]

/-- The beta exponent `q = s p - 1` of the pair mass. -/
theorem pair_exponent_gap : s * p - 1 = 12480377 / 10439740 := by
  norm_num [s, p, increment]

/-- Positivity of the profile parameters and `0 < thetaMin < 1/2`. -/
theorem witness_basic : 0 < s ∧ 0 < a ∧ 0 < p ∧ 0 < epsilon ∧
    0 < thetaMin ∧ thetaMin < 1/2 := by
  norm_num [s, a, p, epsilon, thetaMin, increment]

/-- The Bernstein coefficients are positive. -/
theorem bernsteinCoefficients_pos (i j : Fin 4) : 0 < bernsteinCoefficients i j := by
  fin_cases i <;> fin_cases j <;> norm_num [bernsteinCoefficients]

/-- The shell weights are positive. -/
theorem shellWeights_pos (v : Fin 4) (i : Fin 6) : 0 < shellWeights v i := by
  fin_cases v <;> fin_cases i <;> norm_num [shellWeights]

end UnitDistance.Octic.Witness
