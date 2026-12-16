module

public import UnitDistance.BinaryTower.DirectInertia
public import Mathlib.RingTheory.Frobenius

@[expose] public section

/-! A doubled norm-27 prime has an involution acting nontrivially on every square root of minus one. -/
namespace UnitDistance.BinaryTower.ProfileDirect
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open NumberField NumberFieldAnalysis IsDedekindDomain
open scoped Classical
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
noncomputable section

open ProfileSix (Doubled doubled_norm)
open scoped Pointwise

variable {B K : Type} [Field B] [NumberField B] [Field K] [NumberField K]
  [Algebra B K] [IsGalois B K] {v : Debit.Prime B}

theorem residue_odd (P : Debit.Prime K) (hq : Debit.norm P = 729) :
    ((4:ℕ) : 𝓞 K) ∉ P.asIdeal := by
  intro h
  have hh := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr h)
  have hn : P.asIdeal.absNorm = 729 := hq
  rw [hn,Ideal.absNorm_span_natCast] at hh
  have h3 := dvd_trans (show 3 ∣ 729 by decide) hh
  exact (by decide : ¬ 3 ∣ 4) (Nat.prime_three.dvd_of_dvd_pow h3)

theorem frob_at (hv : Debit.norm v = 27) (h : Doubled K v) (P : PrimeFiber B K v)
    {x : K} (hx : x^2 = -1) : ∃ g : Gal(K/B), g*g = 1 ∧ g x = -x := by
  have := primeFiber_liesOver B K v P
  have := v.isMaximal
  have := P.1.isMaximal
  have hd := Ideal.card_stabilizer_eq (G := Gal(K/B)) v.asIdeal P.1.asIdeal
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal P.1.asIdeal Gal(K/B),
    Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal P.1.asIdeal Gal(K/B),(h P).1,(h P).2,one_mul] at hd
  have hq : Debit.norm P.1 = 729 := by rw [doubled_norm K h P,hv]; rfl
  let _ : Finite (𝓞 K ⧸ P.1.asIdeal) := (Ideal.absNorm_ne_zero_iff _).mp
    (show Debit.norm P.1 ≠ 0 by rw [hq]; decide)
  obtain ⟨g,hg⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 B) Gal(K/B) P.1.asIdeal
  refine ⟨g,?_,?_⟩
  · let a : MulAction.stabilizer Gal(K/B) P.1.asIdeal := ⟨g,IsArithFrobAt.mem_stabilizer hg⟩
    have ha := pow_card_eq_one' (x:=a)
    rw [hd,sq] at ha
    exact congrArg Subtype.val ha
  have hint : IsIntegral ℤ x := by
    apply IsIntegral.of_pow (n:=2) (by decide)
    rw [hx]
    exact isIntegral_one.neg
  let a : 𝓞 K := ⟨x,hint⟩
  have ha : a^2 = -1 := by apply Subtype.ext; exact hx
  have ht : a^4 = 1 := by rw [show 4=2*2 by decide,pow_mul,ha]; ring
  have he := hg.apply_of_pow_eq_one ht (residue_odd P.1 hq)
  have hN : Nat.card (𝓞 B ⧸ P.1.asIdeal.under (𝓞 B)) = 27 := by
    change Nat.card (𝓞 B ⧸ (P.1.under (𝓞 B)).asIdeal) = 27
    rw [P.2,← Submodule.cardQuot_apply,← Ideal.absNorm_apply]
    exact hv
  rw [hN,show 27 = 4*6+2+1 by decide,pow_succ,pow_add,pow_mul,ht,ha] at he
  simp only [one_pow,one_mul,neg_one_mul] at he
  exact congrArg (fun z : 𝓞 K => (z:K)) he

theorem frob (hv : Debit.norm v = 27) (h : Doubled K v)
    {x : K} (hx : x^2 = -1) : ∃ g : Gal(K/B), g*g = 1 ∧ g x = -x := by
  have hh := primeFiber_card_mul_of_uniform B K v 1 2 h
  have : 0 < Module.finrank B K := Module.finrank_pos
  obtain ⟨P⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (PrimeFiber B K v) by omega)
  exact frob_at hv h P hx

end

end UnitDistance.BinaryTower.ProfileDirect
