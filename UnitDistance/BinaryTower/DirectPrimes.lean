module

public import UnitDistance.MixedTower.Relations.Odd
public import Mathlib.NumberTheory.NumberField.ClassNumber

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

/-! Generators of odd powers of primes and their valuations. -/

noncomputable section
open WithZero NumberField IsDedekindDomain
open scoped NumberField
open UnitDistance.MixedTower.Relations

namespace UnitDistance.BinaryTower.DirectRelations

open scoped nonZeroDivisors
variable (B : Type) [Field B] [NumberField B]

theorem no_square {h : ℕ} (hh : Odd h) :
    ¬ IsSquare (exp (-(h:ℤ)) : ℤᵐ⁰) := by
  rintro ⟨x,hx⟩
  rw [← sq] at hx
  have he := congrArg WithZero.log hx
  rw [log_exp,log_pow,two_nsmul] at he
  obtain ⟨k,hk⟩ := hh
  omega

theorem power_generator (v : HeightOneSpectrum (𝓞 B)) :
    ∃ a : 𝓞 B, a ≠ 0 ∧ v.valuation B (a : B) = exp (-(classNumber B : ℤ)) ∧
      ∀ w : HeightOneSpectrum (𝓞 B), w ≠ v → a ∉ w.asIdeal := by
  let h := classNumber B
  let I : (Ideal (𝓞 B))⁰ := ⟨v.asIdeal,mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
  have hi : (v.asIdeal ^ h).IsPrincipal := by
    apply (ClassGroup.mk0_eq_one_iff (pow_mem I.property h)).mp
    change ClassGroup.mk0 (I^h) = 1
    rw [map_pow]
    exact pow_card_eq_one (x := ClassGroup.mk0 I)
  obtain ⟨⟨a,ha⟩⟩ := hi
  change v.asIdeal ^ h = Ideal.span {a} at ha
  have hn : a ≠ 0 := by
    intro h0
    exact pow_ne_zero h v.prime.ne_zero (ha.trans (Submodule.span_singleton_eq_bot.mpr h0))
  refine ⟨a,hn,?_,?_⟩
  · rw [v.valuation_of_algebraMap,v.intValuation_eq_exp_neg_multiplicity hn,← ha,
      multiplicity_pow_self_of_prime v.prime]
  intro w hw hmem
  have hle : v.asIdeal ≤ w.asIdeal := by
    intro x hx
    apply w.isPrime.mem_of_pow_mem h
    apply (show v.asIdeal ^ h ≤ w.asIdeal by
      rw [ha,Ideal.span_singleton_le_iff_mem]
      exact hmem)
    exact Ideal.pow_mem_pow hx _
  exact hw (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top hle).symm)

theorem odd_generator (hp : Odd (classNumber B)) (v : HeightOneSpectrum (𝓞 B)) :
    ∃ a : 𝓞 B, ¬ IsSquare (v.valuation B (a : B)) ∧
      ∀ w : HeightOneSpectrum (𝓞 B), w ≠ v → a ∉ w.asIdeal := by
  obtain ⟨a,_,ha,hw⟩ := power_generator B v
  exact ⟨a,by rw [ha]; exact no_square hp,hw⟩

end UnitDistance.BinaryTower.DirectRelations
