module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Residues of primes which split in the elementary extension

Square roots of −1, −2, 3 and 5 force one of two residues modulo 120.
-/

namespace UnitDistance.MixedTower.Sieve

theorem congruence {p : ℕ} [Fact p.Prime] (h : 7 < p)
    (hi : IsSquare (-1 : ZMod p)) (h2 : IsSquare (-2 : ZMod p))
    (h3 : IsSquare (3 : ZMod p)) (h5 : IsSquare (5 : ZMod p)) :
    p % 120 = 1 ∨ p % 120 = 49 := by
  have hp : p.Prime := Fact.out
  obtain ⟨i, hi⟩ := hi
  have h4 := ZMod.mod_four_ne_three_of_sq_eq_neg_one
    (show i ^ 2 = -1 by rw [sq, ← hi])
  have h8 := (ZMod.exists_sq_eq_neg_two_iff (by omega : p ≠ 2)).mp h2
  have h1 : p % 4 = 1 := by omega
  have hmod {d : ℕ} (hd : 1 < d) (hdp : d < p) : p % d ≠ 0 := by
    intro he
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero he) with ha|ha <;> omega
  have h31 := hmod (d := 3) (by decide) (by omega)
  have h51 := hmod (d := 5) (by decide) (by omega)
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨x, hx⟩ := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
    h1 (by decide : 3 ≠ 2)).mp (by simpa using h3)
  obtain ⟨y, hy⟩ := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
    h1 (by decide : 5 ≠ 2)).mp (by simpa using h5)
  have hx' : ∀ x : ZMod 3, (x*x).val = 0 ∨ (x*x).val = 1 := by decide +kernel
  have hy' : ∀ y : ZMod 5, (y*y).val = 0 ∨ (y*y).val = 1 ∨ (y*y).val = 4 := by
    decide +kernel
  specialize hx' x
  specialize hy' y
  rw [← hx, ZMod.val_natCast] at hx'
  rw [← hy, ZMod.val_natCast] at hy'
  omega

end UnitDistance.MixedTower.Sieve
