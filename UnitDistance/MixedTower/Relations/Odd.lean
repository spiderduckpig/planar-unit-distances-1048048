module

public import UnitDistance.LocalAdicResidue
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# A uniformizer and the nonsquare 2 at a prime of norm 5

In the completion, the valuation of x²−2 is always a square in the
value group. This obstructs 2 from being a norm in the extension
obtained by adjoining a square root of a uniformizer.
-/

noncomputable section
open WithZero IsDedekindDomain
open scoped NumberField

namespace UnitDistance.MixedTower.Relations

theorem odd {a b : ℤᵐ⁰} (ha : a ≠ 0) :
    a ^ 2 ≠ exp (-1 : ℤ) * b ^ 2 := by
  intro he
  have hn : exp (-1 : ℤ) * b ^ 2 ≠ 0 := he ▸ pow_ne_zero 2 ha
  have hx := congrArg WithZero.log he
  rw [log_pow, log_mul (by simp) (right_ne_zero_of_mul hn), log_exp,
      log_pow, two_nsmul, two_nsmul] at hx
  omega

theorem pi_nonsquare {A : Type*} [Field A] (v : Valuation A ℤᵐ⁰) {π : A}
    (hπ : v π = exp (-1 : ℤ)) : ¬ IsSquare π := by
  rintro ⟨x,hx⟩
  rw [hx, ← sq, map_pow] at hπ
  have hne : v x ≠ 0 := by
    rintro h
    simp [h] at hπ
    exact exp_ne_zero hπ.symm
  exact odd (b := 1) hne (by simpa using hπ)

theorem no_norm {A : Type*} [Field A] (v : Valuation A ℤᵐ⁰) {π : A}
    (hπ : v π = exp (-1 : ℤ))
    (hc : Nat.card (IsLocalRing.ResidueField v.integer) = 5) (x y : A) :
    x^2 - π * y^2 ≠ 2 := by
  intro he
  have eq : v (x^2 - 2) = exp (-1 : ℤ) * v y ^ 2 := by
    rw [show x^2 - 2 = π * y^2 by rw [← he]; ring, map_mul, map_pow, hπ]
  by_cases hx : v x ≤ 1
  · let z : v.integer := ⟨x,hx⟩
    have hunit : IsUnit (z ^ 2 - 2) := by
      by_contra h
      let k := IsLocalRing.ResidueField v.integer
      have : Finite k := Nat.finite_of_card_ne_zero (by rw [hc]; decide)
      let : Fintype k := Fintype.ofFinite k
      let e := (ZMod.ringEquivOfPrime k (by decide : Nat.Prime 5)
        (by rw [← Nat.card_eq_fintype_card]; exact hc)).symm
      have hz : IsLocalRing.residue v.integer (z^2 - 2) = 0 := by
        rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        exact h
      apply (by decide +kernel : ∀ t : ZMod 5, t^2 - 2 ≠ 0) (e (IsLocalRing.residue _ z))
      simpa [map_ofNat] using congrArg e hz
    have hu : v (x^2 - 2) = 1 := by
      have hm : v ((z^2 - 2 : v.integer) : A) = 1 := by
        refine le_antisymm (z^2 - 2 : v.integer).2 (le_of_not_gt ?_)
        intro hlt
        exact (Valuation.Integer.not_isUnit_iff_valuation_lt_one.mpr hlt) hunit
      simpa [z, ← one_add_one_eq_two] using hm
    apply odd (a := 1) (b := v y) one_ne_zero
    rw [one_pow, ← hu, eq]
  · have hl : v 2 < v (x^2) := by
      have h2 : v 2 ≤ 1 := by
        rw [← one_add_one_eq_two]
        simpa using v.map_add 1 1
      rw [map_pow]
      exact h2.trans_lt (one_lt_pow₀ (lt_of_not_ge hx) (by decide))
    rw [v.map_sub_eq_of_lt_left hl, map_pow] at eq
    exact odd ((zero_lt_one.trans (lt_of_not_ge hx)).ne') eq

end UnitDistance.MixedTower.Relations
