module

public import UnitDistance.BinaryTower.DirectResidue
public import Mathlib.NumberTheory.NumberField.ClassNumber

@[expose] public section

/-! The small-prime census, including the dyads of norms 16 and 32 and the norm-27 mark. -/
namespace UnitDistance.BinaryTower.Direct
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open NumberField
noncomputable section

def Census (p q : ℕ) : Prop :=
  (p = 2 ∧ q = 2) ∨
  (p = 2 ∧ q = 4) ∨
  (p = 2 ∧ q = 8) ∨
  (p = 2 ∧ q = 16) ∨
  (p = 2 ∧ q = 32) ∨
  (p = 3 ∧ q = 3) ∨
  (p = 3 ∧ q = 9) ∨
  (p = 3 ∧ q = 27) ∨
  (p = 5 ∧ q = 5) ∨
  (p = 7 ∧ q = 7) ∨
  (p = 11 ∧ q = 11) ∨
  (p = 13 ∧ q = 13) ∨
  (p = 17 ∧ q = 17)

set_option synthInstance.maxSize 4096 in
theorem census {p n : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hl : p^n ≤ 17 ∨ (p=2 ∧ p^n ≤ 32) ∨ (p=3 ∧ p^n ≤ 27)) :
    Census p (p^n) := by
  have ha := hp.two_le
  have h₁ : p ≤ p^n := by simpa using Nat.pow_le_pow_right hp.pos hn
  have h₂ : 2^n ≤ p^n := Nat.pow_le_pow_left ha n
  have h₃ : p < 18 := by omega
  have h₄ : n < 6 := by
    by_contra! h
    have h₅ : 64 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have e : ∀ i : Fin 18, ∀ j : Fin 6, i.val.Prime → 0 < j.val →
      (i.val^j.val ≤ 17 ∨ (i.val=2 ∧ i.val^j.val ≤ 32) ∨ (i.val=3 ∧ i.val^j.val ≤ 27)) →
      Census i.val (i.val^j.val) := by
    unfold Census
    decide +kernel
  exact e ⟨p,h₃⟩ ⟨n,h₄⟩ hp hn hl

theorem eq_span {P : Ideal (𝓞 A)} (h0 : P ≠ ⊥) {a : 𝓞 A} (ha : a ∈ P)
    (he : Algebra.norm ℤ a = (P.absNorm:ℤ)) : P = Ideal.span {a} := by
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr ha)
  have hp : 0 < P.absNorm := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr h0)
  have hnorm : J.absNorm = 1 := by
    apply Nat.eq_of_mul_eq_mul_left hp
    rw [← map_mul,← hJ,Ideal.absNorm_span_singleton,he,Int.natAbs_natCast,mul_one]
  rw [hJ,Ideal.absNorm_eq_one_iff.mp hnorm,Ideal.mul_top]

def At (P : Ideal (𝓞 A)) (a : V) : Prop := P = Ideal.span {a.ev root}

theorem small_classify {P : Ideal (𝓞 A)} [hP : P.IsPrime] (h0 : P ≠ ⊥)
    {p : ℕ} (hp : (p:𝓞 A) ∈ P) (hc : Census p P.absNorm) :
    (P.absNorm = 11 ∧ At P over11) ∨ (P.absNorm = 16 ∧ At P dyad4) ∨
    (P.absNorm = 17 ∧ At P over17) ∨ (P.absNorm = 27 ∧ At P mark) ∨
    (P.absNorm = 32 ∧ At P dyad5) := by
  let _ := hP.isMaximal h0
  let F := 𝓞 A ⧸ P
  let _ : Field F := Ideal.Quotient.field P
  let _ : Finite F := (Ideal.absNorm_ne_zero_iff P).mp (Ideal.absNorm_eq_zero_iff.not.mpr h0)
  let _ : Fintype F := Fintype.ofFinite F
  let f : 𝓞 A →+* F := Ideal.Quotient.mk P
  let x := f root
  have hF : Fintype.card F = P.absNorm := by
    rw [Fintype.card_eq_nat_card,Ideal.absNorm_apply,Submodule.cardQuot_apply]
  have hx : H x = 0 := by rw [show x = f root from rfl,← map_H,eq_root,map_zero]
  have ht : (p:F) = 0 := by rw [← map_natCast f]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hp
  have hw := FiniteField.pow_card x
  rw [hF] at hw
  have gen {v : V} (hv : v.ev x = 0) (he : Algebra.norm ℤ (v.ev root) = (P.absNorm:ℤ)) :
      At P v := by
    apply eq_span h0 _ he
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change f (v.ev root) = 0
    rw [V.map_ev]
    exact hv
  rcases hc with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> rw [h] at hw
  · exact (residue2 hx ht hw).elim
  · exact (residue4 hx ht hw).elim
  · exact (residue8 hx ht hw).elim
  · right; left
    exact ⟨h,gen (residue16 hx ht hw) (by rw [norm_dyad4,h]; rfl)⟩
  · right; right; right; right
    exact ⟨h,gen (residue32 hx ht hw) (by rw [norm_dyad5,h]; rfl)⟩
  · exact (residue3 hx ht hw).elim
  · exact (residue9 hx ht hw).elim
  · right; right; right; left
    exact ⟨h,gen (residue27 hx ht hw) (by rw [norm_mark,h]; rfl)⟩
  · exact (residue5 hx ht hw).elim
  · exact (residue7 hx ht hw).elim
  · left
    exact ⟨h,gen (residue11 hx ht hw) (by rw [norm_over11,h]; rfl)⟩
  · exact (residue13 hx ht hw).elim
  · right; right; left
    exact ⟨h,gen (residue17 hx ht hw) (by rw [norm_over17,h]; rfl)⟩

end

end UnitDistance.BinaryTower.Direct
