module

public import UnitDistance.BinaryTower.MarkList
public import Mathlib.Algebra.CharP.CharAndCard
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-! An involution on a residue field of order p⁴ fixes every fourth
root of unity. Hence conjugation that negates i cannot fix the prime. -/
namespace UnitDistance.BinaryTower.ProfileSix
open NumberField NumberFieldAnalysis RelativeIdealCosets
open scoped Classical
set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2500000
noncomputable section

theorem quartic_fixed {L : Type} [Field L] [Fintype L] {p : ℕ} [Fact p.Prime]
    (hc : Fintype.card L = p^4) (hp : p%4=3) (f : L ≃+* L) (hf : Function.Involutive f)
    {a : L} (ha : a^4 = 1) : f a = a := by
  haveI : CharP L p := charP_of_card_eq_prime_pow hc
  letI : Algebra (ZMod p) L := ZMod.algebra _ _
  have hdeg : Module.finrank (ZMod p) L = 4 := by
    have hh := Module.card_eq_pow_finrank (K:=ZMod p) (V:=L)
    rw [hc,ZMod.card] at hh
    exact (Nat.pow_right_injective (Fact.out (p:=p.Prime)).one_lt hh).symm
  let g : Gal(L/ZMod p) :=
    { f with
      commutes' := by
        intro r
        exact DFunLike.congr_fun (Subsingleton.elim (f.toRingHom.comp
          (algebraMap (ZMod p) L)) (algebraMap (ZMod p) L)) r }
  have hg : g^2 = 1 := by
    rw [pow_two]
    exact AlgEquiv.ext (fun x => hf x)
  let t := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) L
  obtain ⟨i,hi⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) L).surjective g
  change t^i.val = g at hi
  rw [← hi,← pow_mul] at hg
  have hd := orderOf_dvd_of_pow_eq_one hg
  rw [show orderOf t = 4 by
    rw [FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic,hdeg]] at hd
  have hx := i.isLt.trans_eq hdeg
  change g a = _
  rw [← hi]
  rcases (by omega : i.val=0 ∨ i.val=2) with h|h
  · rw [h,pow_zero]; rfl
  rw [h,pow_two]
  change (a ^ Fintype.card (ZMod p)) ^ Fintype.card (ZMod p) = a
  rw [ZMod.card,← pow_mul,← pow_mod_orderOf]
  have he := orderOf_dvd_of_pow_eq_one ha
  have hu : (p*p)%4=1 := by rw [Nat.mul_mod,hp]
  rw [← Nat.mod_mod_of_dvd (p*p) he,hu,pow_mod_orderOf,pow_one]

theorem quartic_impossible {L : Type} [Field L] [Fintype L] {p : ℕ} [Fact p.Prime]
    (hc : Fintype.card L = p^4) (hp : p%4=3) (f : L ≃+* L) (hf : Function.Involutive f)
    {a : L} (ha : a^2 = -1) (hn : f a = -a) : False := by
  have ht := quartic_fixed hc hp f hf (a:=a) (by rw [show 4=2*2 by decide,pow_mul,ha]; ring)
  have hne : a ≠ 0 := fun he => by simp [he] at ha
  have h0 : (2:L)=0 := (mul_eq_zero.mp (show (2:L)*a=0 by
    rw [two_mul]; exact neg_eq_iff_add_eq_zero.mp (hn.symm.trans ht))).resolve_right hne
  haveI : CharP L p := charP_of_card_eq_prime_pow hc
  have h := (CharP.cast_eq_zero_iff L p 2).mp (by simpa using h0)
  have := Nat.le_of_dvd (by decide : 0<2) h
  omega

end
end UnitDistance.BinaryTower.ProfileSix
