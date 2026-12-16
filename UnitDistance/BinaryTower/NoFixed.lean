module

public import UnitDistance.BinaryTower.QuarticResidue

@[expose] public section

/-! Conjugate pairs of fourth-power norm in the presence of i. -/
namespace UnitDistance.BinaryTower.ProfileSix
open NumberField NumberFieldAnalysis RelativeIdealCosets
open scoped Classical
set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2400000
noncomputable section

variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] [Algebra.IsQuadraticExtension F K]
  (ι : K ≃ₐ[F] K)

def NegatesI : Prop := ∃ w : K, w^2 = -1 ∧ ι w = -w

theorem free_fourth (hι : ι ≠ 1) (hi : NegatesI ι)
    {p : ℕ} [Fact p.Prime] (hp : p%4=3) : FreeAt ι (p^4) := by
  obtain ⟨w,hw,hneg⟩ := hi
  have hint : IsIntegral ℤ w := by
    apply IsIntegral.of_pow (n:=2) (by decide)
    rw [hw]
    exact isIntegral_one.neg
  let a : 𝓞 K := ⟨w,hint⟩
  let t := RingOfIntegers.mapRingEquiv ι.toRingEquiv
  have he : a^2 = -1 := by apply Subtype.ext; exact hw
  have ha : t a = -a := by apply Subtype.ext; exact hneg
  intro P hf
  let I := P.1.asIdeal
  letI : I.IsMaximal := P.1.isPrime.isMaximal P.1.ne_bot
  letI : Field (𝓞 K ⧸ I) := Ideal.Quotient.field I
  have hn : Nat.card (𝓞 K ⧸ I) = p^4 := P.2
  letI : Finite (𝓞 K ⧸ I) := Nat.finite_of_card_ne_zero (by rw [hn]; exact pow_ne_zero _ (by
    have h : 0 < p := by omega
    omega))
  letI : Fintype (𝓞 K ⧸ I) := Fintype.ofFinite _
  let f := Ideal.quotientEquiv I I t hf.symm
  have hfun (x : 𝓞 K) : f (Ideal.Quotient.mk I x) = Ideal.Quotient.mk I (t x) := by
    exact Ideal.quotientEquiv_mk _ _ _ _ x
  have hinv : Function.Involutive f := by
    intro y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    have h : t (t x) = x := by
      apply Subtype.ext
      exact UnitDistance.RelativeUnits.quadratic_automorphism_involutive ι hι (x:K)
    rw [hfun,hfun,h]
  rw [Nat.card_eq_fintype_card] at hn
  refine quartic_impossible hn hp f hinv (a:=Ideal.Quotient.mk I a) ?_ ?_
  · rw [← map_pow,he,map_neg,map_one]
  · rw [hfun,ha,map_neg]

theorem free_marks (hι : ι ≠ 1) (hi : NegatesI ι) :
    FreeAt ι 2401 ∧ FreeAt ι 14641 := by
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact ⟨free_fourth ι hι hi (p:=7) (by decide),free_fourth ι hι hi (p:=11) (by decide)⟩

end
end UnitDistance.BinaryTower.ProfileSix
