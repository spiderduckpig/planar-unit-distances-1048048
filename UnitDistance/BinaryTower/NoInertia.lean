module

public import UnitDistance.BinaryTower.MarkedFibers
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.NumberTheory.RamificationInertia.Galois

@[expose] public section

/-!
# A direct test for finite unramifiedness

Conjugation negates i, so inertia can only occur over 2. It sends y
to its reciprocal. If it fixed the residue of y in characteristic two,
that residue would be one. The unit y-1 rules this out.
-/
namespace UnitDistance.BinaryTower.ProfileSix
open NumberField NumberFieldAnalysis
open scoped Classical
set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2400000
noncomputable section

variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
    [Algebra F K] [Algebra.IsQuadraticExtension F K]

theorem excluded (I : Ideal (𝓞 K)) [I.IsMaximal] (ι : K ≃ₐ[F] K)
    (hi : NegatesI ι) (y : 𝓞 K) (hy : (ι • y)*y = 1) (hu : IsUnit (y-1)) :
    ι ∉ I.inertia Gal(K/F) := by
  obtain ⟨w,hw,hneg⟩ := hi
  have hint : IsIntegral ℤ w := by
    apply IsIntegral.of_pow (n:=2) (by decide)
    rw [hw]
    exact isIntegral_one.neg
  let a : 𝓞 K := ⟨w,hint⟩
  have ha : ι • a = -a := by apply Subtype.ext; exact hneg
  have hs : a^2 = -1 := by apply Subtype.ext; exact hw
  letI := Ideal.Quotient.field I
  let f := Ideal.Quotient.mk I
  intro h
  have hl (x : 𝓞 K) : f (ι • x) = f x := by
    rw [← sub_eq_zero,← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_inertia.mp h x)
  have h₁ := hl a
  rw [ha,map_neg] at h₁
  have h₂ : (f a)^2 = -1 := by rw [← map_pow,hs,map_neg,map_one]
  have hn : f a ≠ 0 := by intro he; simp [he] at h₂
  have ht : (2:𝓞 K ⧸ I) = 0 := (mul_eq_zero.mp (show (2:𝓞 K ⧸ I) * f a = 0 by
    rw [two_mul]; exact neg_eq_iff_add_eq_zero.mp h₁)).resolve_right hn
  have h₃ : f y * f y = 1 := by
    have hf := congrArg f hy
    rwa [map_mul,hl,map_one] at hf
  apply (hu.map f).ne_zero
  rw [map_sub,map_one]
  apply eq_zero_of_pow_eq_zero (n:=2)
  rw [sub_sq,ht,zero_mul,mul_one,sub_zero,pow_two,h₃,one_pow,one_add_one_eq_two,ht]

theorem unramified (ι : K ≃ₐ[F] K) (hι : ι ≠ 1)
    (hi : NegatesI ι) (y : 𝓞 K) (hy : (ι • y)*y = 1) (hu : IsUnit (y-1)) :
    FiniteUnramified F K := by
  intro P hP
  letI := hP
  by_cases hp : P = ⊥
  · subst P
    exact Algebra.isUnramifiedAt_bot
  let Q : Debit.Prime K := ⟨P,hP.isPrime,hp⟩
  let v := Q.under (𝓞 F)
  letI : P.LiesOver v.asIdeal := ⟨rfl⟩
  letI := v.isPrime
  have he : P.inertia Gal(K/F) = ⊥ := by
    refine eq_bot_iff.mpr fun g hg => ?_
    rcases UnitDistance.RelativeUnits.automorphism_eq_one_or ι hι g with h|rfl
    · exact Subgroup.mem_bot.mpr h
    exact (excluded P _ hi y hy hu hg).elim
  apply Ideal.ramificationIdx_eq_one_iff.mp
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal P Gal(K/F),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G:=Gal(K/F)) v.asIdeal P,he]
  simp

end
end UnitDistance.BinaryTower.ProfileSix
