module

public import UnitDistance.BinaryTower.MarkStageField
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

/-! A prime of norm 3 modulo 4 cannot have residue degree one
in a field containing a square root of minus one. A local degree bound
of two then forces the full pair of indices, with no different estimate. -/

noncomputable section
open NumberField IsDedekindDomain
open scoped Classical NumberField
namespace UnitDistance.BinaryTower.ProfileDirect.MarkStage

attribute [local instance] Ideal.Quotient.field in
theorem exact_indices {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 K))
    (hw : w.asIdeal.LiesOver v.asIdeal)
    (hn : v.asIdeal.absNorm % 4 = 3) {x : K} (hx : x^2 = -1)
    (h : w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) ≤ 2) :
    w.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ w.asIdeal.inertiaDeg (𝓞 F) = 2 := by
  have := w.isPrime
  have := w.isMaximal
  have := v.isMaximal
  have he := Ideal.ramificationIdx_pos w.asIdeal (𝓞 F)
  have hf := Ideal.inertiaDeg_pos w.asIdeal (𝓞 F)
  have hne : w.asIdeal.inertiaDeg (𝓞 F) ≠ 1 := by
    intro h1
    have hc := Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal
    rw [h1,pow_one] at hc
    let _ : Finite (𝓞 K ⧸ w.asIdeal) := (Ideal.absNorm_ne_zero_iff _).mp
      (Ideal.absNorm_eq_zero_iff.not.mpr w.ne_bot)
    let _ := Fintype.ofFinite (𝓞 K ⧸ w.asIdeal)
    have hint : IsIntegral ℤ x := by
      apply IsIntegral.of_pow (n:=2) (by decide)
      rw [hx]
      exact isIntegral_one.neg
    let a : 𝓞 K := ⟨x,hint⟩
    have ha : a^2 = -1 := Subtype.ext hx
    have hi : IsSquare (-1 : 𝓞 K ⧸ w.asIdeal) :=
      ⟨Ideal.Quotient.mk w.asIdeal a,by rw [← sq,← map_pow,ha,map_neg,map_one]⟩
    apply FiniteField.isSquare_neg_one_iff.mp hi
    rw [← Nat.card_eq_fintype_card,← Submodule.cardQuot_apply,← Ideal.absNorm_apply,← hc,hn]
  have hf2 : 2 ≤ w.asIdeal.inertiaDeg (𝓞 F) := by omega
  have he2 := (Nat.mul_le_mul_left (w.asIdeal.ramificationIdx (𝓞 F)) hf2).trans h
  have he1 : w.asIdeal.ramificationIdx (𝓞 F) = 1 := by omega
  rw [he1,one_mul] at h
  exact ⟨he1,h.antisymm hf2⟩

end UnitDistance.BinaryTower.ProfileDirect.MarkStage
