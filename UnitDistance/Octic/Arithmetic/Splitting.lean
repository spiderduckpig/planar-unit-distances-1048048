module

public import UnitDistance.Octic.Geometry.WitnessPrimePairs
public import UnitDistance.GaloisConjugationFixedField

@[expose] public section
set_option autoImplicit false

/-!
# Splitting over the conjugation-fixed subfield

For each of 3, 5, 7, 2 there is an imaginary quadratic subfield in which that
prime splits. The respective radicands are −35, −1, −3 and −15. This argument
avoids a separate calculation of the inertia and Frobenius actions.
-/

noncomputable section

open NumberField NumberField.ComplexEmbedding UnitDistance.NumberFieldAnalysis

namespace UnitDistance.Octic

variable {K : Type*} [Field K] [NumberField K]
    (φ : K →+* ℂ) (c : Gal(K/ℚ)) (hc : IsConj φ c)

include hc in
theorem conjugation_negates {d : ℕ} (hd : 0 < d)
    (x : K) (hx : x^2 = -(d:K)) : c x = -x := by
  have hz : (φ x)^2 = -(d:ℂ) := by
    simpa only [map_pow, map_neg, map_natCast] using congrArg φ hx
  have hre : (φ x).re^2 - (φ x).im^2 = -(d:ℝ) := by
    simpa [pow_two, Complex.mul_re] using congrArg Complex.re hz
  have him : (φ x).re * (φ x).im = 0 := by
    have h := congrArg Complex.im hz
    simp [pow_two, Complex.mul_im] at h
    linarith
  have hzero : (φ x).re = 0 := by
    rcases mul_eq_zero.mp him with h | h
    · exact h
    · rw [h] at hre
      nlinarith [sq_nonneg (φ x).re, show (0:ℝ) < d by positivity]
  apply φ.injective
  rw [hc.eq, map_neg]
  apply Complex.ext <;> simp [hzero]

include hc in
theorem moves_of_negative_square {q d p b a : ℕ} {m n : ℤ}
    (hd : 0 < d) (x : K) (hx : x^2 = -(d:K))
    (P : PrimeNormFiber K q) (hp : q.minFac = p)
    (hfac : d + b^2 = p*a) (hunit : m*p + n*(2*b) = 1) :
    Ideal.map (RingOfIntegers.mapRingHom c.toRingHom) P.1.asIdeal ≠ P.1.asIdeal := by
  let J := P.1.asIdeal
  let f := RingOfIntegers.mapRingHom c.toRingHom
  have hpJ : (p:𝓞 K) ∈ J := hp ▸ primeNormFiber_minFac_mem K P
  let z : 𝓞 K := ⟨x, by
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [hx]
    exact (isIntegral_natCast d).neg⟩
  have hz : z^2 = -(d:𝓞 K) := by
    apply RingOfIntegers.coe_injective
    rw [map_pow, map_neg, map_natCast]
    exact hx
  have hf : f z = -z := by
    apply RingOfIntegers.coe_injective
    exact conjugation_negates φ c hc hd x hx
  have hprod : (z - b) * (z + b) ∈ J := by
    have ht : (d:𝓞 K) + b^2 = (p:𝓞 K)*a := by exact_mod_cast hfac
    rw [show (z - b) * (z + b) = -((p:𝓞 K)*a) by linear_combination hz - ht]
    exact J.neg_mem (J.mul_mem_right _ hpJ)
  intro h
  have hmap : ∀ y ∈ J, f y ∈ J := by
    intro y hy
    have hy' : f y ∈ Ideal.map f J := Ideal.mem_map_of_mem f hy
    exact (show Ideal.map f J = J from h) ▸ hy'
  have htwo : (2:𝓞 K)*b ∈ J := by
    rcases P.1.isPrime.mem_or_mem hprod with h₁ | h₂
    · have h₃ := hmap _ h₁
      rw [map_sub, hf, map_natCast] at h₃
      rw [show (2:𝓞 K)*b = - ((z - b) + (-z - b)) by ring]
      exact J.neg_mem (J.add_mem h₁ h₃)
    · have h₃ := hmap _ h₂
      rw [map_add, hf, map_natCast] at h₃
      rw [show (2:𝓞 K)*b = (z + b) + (-z + b) by ring]
      exact J.add_mem h₂ h₃
  have hone : (1:𝓞 K) ∈ J := by
    have hcast := congrArg (Int.castRingHom (𝓞 K)) hunit
    simp only [map_add, map_mul, map_natCast, map_ofNat, map_one, Int.coe_castRingHom] at hcast
    rw [← hcast]
    exact J.add_mem (J.mul_mem_left _ hpJ) (J.mul_mem_left _ htwo)
  exact P.1.isPrime.ne_top ((Ideal.eq_top_iff_one J).mpr hone)

open Polynomial in
include hc in
theorem moves_two {q : ℕ} (b : K) (hb : b^2 = -15)
    (P : PrimeNormFiber K q) (hp : q.minFac = 2) :
    Ideal.map (RingOfIntegers.mapRingHom c.toRingHom) P.1.asIdeal ≠ P.1.asIdeal := by
  let J := P.1.asIdeal
  let f := RingOfIntegers.mapRingHom c.toRingHom
  have hpJ : (2:𝓞 K) ∈ J := by
    have h := primeNormFiber_minFac_mem K P
    rw [hp] at h
    norm_num at h
    exact h
  have hb' : c b = -b := conjugation_negates φ c hc (d := 15) (by decide) b (by simpa using hb)
  have hz : ((1+b)/2)^2 - ((1+b)/2 - 4) = 0 := by linear_combination hb / 4
  let z : 𝓞 K := ⟨(1+b)/2, by
    refine ⟨X^2-(X-C (4:ℤ)), monic_X_pow_sub ?_,?_⟩
    · exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt (by norm_num)
        (lt_of_le_of_lt degree_C_le (by norm_num)))
    · simpa using hz⟩
  have hz' : z * (1-z) = 4 := by
    apply RingOfIntegers.coe_injective
    rw [map_mul,map_sub,map_one,map_ofNat]
    change (1+b)/2 * (1-(1+b)/2) = 4
    linear_combination -hz
  have haf : f z = 1-z := by
    apply RingOfIntegers.coe_injective
    rw [map_sub,map_one]
    change c ((1+b)/2) = 1 - (1+b)/2
    rw [map_div₀,map_add,map_one,map_ofNat,hb']
    ring
  have hprod : z*(1-z) ∈ J := by
    rw [hz', show (4:𝓞 K) = 2*2 by norm_num]
    exact J.mul_mem_left _ hpJ
  intro h
  have hmap : ∀ y ∈ J, f y ∈ J := by
    intro y hy
    have hy' : f y ∈ Ideal.map f J := Ideal.mem_map_of_mem f hy
    exact (show Ideal.map f J = J from h) ▸ hy'
  apply P.1.isPrime.ne_top
  apply (Ideal.eq_top_iff_one _).mpr
  rcases P.1.isPrime.mem_or_mem hprod with h₁ | h₂
  · have ht := hmap _ h₁
    rw [haf] at ht
    simpa only [sub_add_cancel] using J.add_mem ht h₁
  · have ht := hmap _ h₂
    rw [map_sub,map_one,haf,sub_sub_cancel] at ht
    simpa only [sub_add_cancel] using J.add_mem h₂ ht

include hc in
theorem moves_witness_primes (a i r : K) (ha : a^2 = -35) (hi : i^2 = -1) (hr : r^2 = 3)
    (b : K) (hb : b^2 = -15) (v : Fin 4) (P : PrimeNormFiber K (Witness.primeNorm v)) :
    Ideal.map (RingOfIntegers.mapRingHom c.toRingHom) P.1.asIdeal ≠ P.1.asIdeal := by
  fin_cases v
  · exact moves_of_negative_square φ c hc (d := 35) (p := 3) (b := 1) (a := 12)
      (m := 1) (n := -1) (by decide) a (by simpa using ha) P (by decide +kernel)
      (by decide) (by decide)
  · exact moves_of_negative_square φ c hc (d := 1) (p := 5) (b := 2) (a := 1)
      (m := 1) (n := -1) (by decide) i (by simpa using hi) P (by decide +kernel)
      (by decide) (by decide)
  · exact moves_of_negative_square φ c hc (d := 3) (p := 7) (b := 2) (a := 1)
      (m := -1) (n := 2) (by decide) (i*r) (by rw [mul_pow, hi, hr]; norm_num)
      P (by decide +kernel) (by decide) (by decide)
  · exact moves_two φ c hc b hb P (by decide +kernel)

end UnitDistance.Octic
