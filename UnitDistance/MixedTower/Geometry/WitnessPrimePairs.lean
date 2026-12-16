-- Adapted from UnitDistance.Sqrt241.Geometry.WitnessPrimePairs (see lean/NOTICE).
module

public import UnitDistance.WitnessPrimePairs
public import UnitDistance.ConjugatePrimePairs
public import UnitDistance.Octic.Arithmetic.Splitting
public import UnitDistance.MixedTower.Witness

@[expose] public section
set_option backward.privateInPublic true

/-! Copy of `UnitDistance.WitnessPrimePairs` for the witness `UnitDistance.MixedTower.Witness`:
only its witness-dependent declarations, moved to `UnitDistance.MixedTower`;
generic declarations are used from the original. -/
set_option autoImplicit false


/-! The four exact paired-prime multiplicities from actual local degrees. -/
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
namespace UnitDistance.MixedTower.Witness
open UnitDistance.RelativeIdealCosets UnitDistance.NumberFieldAnalysis

/-- The four independently specified integer residue-field cardinalities. -/
def primeNorm (a : Fin 4) : ℕ := primes a ^ residueDegree a

theorem primeNorm_injective : Function.Injective primeNorm := by decide +kernel

theorem primes_prime (a : Fin 4) : (primes a).Prime := by
  have h : ∀a : Fin 4, (primes a).Prime := by decide +kernel
  exact h a

theorem residueDegree_pos (a : Fin 4) : 0 < residueDegree a := by
  have h : ∀a : Fin 4, 0 < residueDegree a := by decide +kernel
  exact h a

@[simp] theorem primeNorm_cast (a : Fin 4) : (primeNorm a : ℝ) = residueCard a := by
  simp [primeNorm,residueCard]

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K] [Algebra.IsQuadraticExtension F K]
variable (ι : K ≃ₐ[F] K) (hι : ι ≠ 1)

abbrev ActualPrimePairIndex := PrimePairIndex ι hι primeNorm

def actualPrimePairs : PrimePairFamily ι (ActualPrimePairIndex ι hι) :=
  normPrimePairFamily ι hι primeNorm primeNorm_injective

@[simp] theorem actualPrimePairs_norm (s : ActualPrimePairIndex ι hι) :
    (Ideal.absNorm ((actualPrimePairs ι hι).prime (s,false)).asIdeal : ℝ) =
      residueCard s.1 := by
  unfold actualPrimePairs
  rw [normPrimePairFamily_norm,primeNorm_cast]

/-- The actual counts are specified independently of absolute normality. -/
def Census (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ v, normalizedPrimeNormCount K (primeNorm v) =
    1 / (effectiveIndex v * residueDegree v)

/-- The ambient Galois stages before selection have a smaller dyadic density. -/
def ambientIndex : Fin 4 → ℝ := ![8,8,1,4096/5]

def AmbientCensus (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ v, normalizedPrimeNormCount K (primeNorm v) =
    1 / (ambientIndex v * residueDegree v)

/-- Passing from the counts in K to split-prime multiplicities over the fixed field. -/
theorem actualPrimePairs_multiplicity (a : Fin 4)
    (hc : Census K)
    (hfree : ∀P : PrimeNormFiber K (primeNorm a),
      conjugateIdeal ι P.1.asIdeal ≠ P.1.asIdeal) :
    (Fintype.card {s : ActualPrimePairIndex ι hι // s.1 = a} : ℝ) *
      (effectiveIndex a * residueDegree a) = Module.finrank ℚ F := by
  have hpair := primePairIndexFiber_card_mul_two ι hι primeNorm a hfree
  have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have hcountR := hc a
  rw [normalizedPrimeNormCount,div_eq_div_iff hd (by
    fin_cases a <;> norm_num [effectiveIndex,residueDegree]),one_mul] at hcountR
  have hdegree : Module.finrank ℚ K = Module.finrank ℚ F * 2 := by
    rw [← Module.finrank_mul_finrank ℚ F K,Algebra.IsQuadraticExtension.finrank_eq_two F K]
  have hpairR : (Fintype.card {s : ActualPrimePairIndex ι hι // s.1 = a} : ℝ)*2 =
      (primeNormCount K (primeNorm a) : ℝ) := by
    simp only [← Nat.card_eq_fintype_card] at hpair ⊢
    exact_mod_cast hpair
  have hdegreeR : (Module.finrank ℚ K : ℝ) = (Module.finrank ℚ F : ℝ)*2 := by
    exact_mod_cast hdegree
  have hm := congrArg (fun x : ℝ => x*((effectiveIndex a : ℝ)*residueDegree a)) hpairR
  nlinarith

open NumberField.ComplexEmbedding

/-- Using √−2 at 3 and √−3 at 7 works even without normality of K over ℚ. -/
theorem moves (φ : K →+* ℂ) (c : Gal(K/ℚ)) (hc : IsConj φ c)
    (a i r b : K) (ha : a^2 = -2) (hi : i^2 = -1) (hr : r^2 = 3)
    (hb : b^2 = -15) (v : Fin 4) (P : PrimeNormFiber K (primeNorm v)) :
    Ideal.map (RingOfIntegers.mapRingHom c.toRingHom) P.1.asIdeal ≠ P.1.asIdeal := by
  fin_cases v
  · exact Octic.moves_of_negative_square φ c hc (d := 2) (p := 3) (b := 1) (a := 1)
      (m := 1) (n := -1) (by decide) a (by simpa using ha) P (by decide +kernel)
      (by decide) (by decide)
  · exact Octic.moves_of_negative_square φ c hc (d := 1) (p := 5) (b := 2) (a := 1)
      (m := 1) (n := -1) (by decide) i (by simpa using hi) P (by decide +kernel)
      (by decide) (by decide)
  · exact Octic.moves_of_negative_square φ c hc (d := 3) (p := 7) (b := 2) (a := 1)
      (m := -1) (n := 2) (by decide) (i*r) (by rw [mul_pow, hi, hr]; norm_num)
      P (by decide +kernel) (by decide) (by decide)
  · exact Octic.moves_two φ c hc b hb P (by decide +kernel)

end UnitDistance.MixedTower.Witness
