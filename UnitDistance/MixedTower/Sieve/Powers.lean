module

public import UnitDistance.MixedTower.Sieve.Frame
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Verifying modular exponentiation in a prime field

Only the residues in ℕ are used in the computation. The theorems below
interpret every successful test in the field.
-/

namespace UnitDistance.MixedTower.Sieve

/-- Binary powering with a fixed number of bits. -/
def power (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, n =>
    let t := power p a k (n / 2)
    (t * t * (if n % 2 = 0 then 1 else a)) % p

theorem power_cast (p a k n : ℕ) (h : n < 2 ^ k) :
    (power p a k n : ZMod p) = (a : ZMod p) ^ n := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    simp [this, power]
  | succ k ih =>
    rw [pow_succ] at h
    have hk := ih (n / 2) (by omega)
    rw [power, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, hk, ← sq, ← pow_mul]
    split
    · rw [Nat.cast_one, mul_one]
      congr 1
      omega
    · rw [← pow_succ]
      congr 1
      omega

/-- Check a residue modulo p for a signed integer expression. -/
def residue (p : ℕ) (x : ℤ) : ℕ := (x % p).toNat

theorem residue_cast (p : ℕ) (hp : 0 < p) (x : ℤ) :
    (residue p x : ZMod p) = (x : ZMod p) := by
  unfold residue
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
    ZMod.intCast_mod]

def value (p i r u v : ℕ) (j : Fin 11) : ℕ :=
  residue p (rad j (i : ℤ) r u v)

theorem value_cast (p i r u v : ℕ) (hp : 0 < p) (j : Fin 11) :
    (value p i r u v j : ZMod p) = rad j (i : ZMod p) r u v := by
  rw [value, residue_cast _ hp]
  exact (map_rad (Int.castRingHom (ZMod p)) j i r u v).trans (by simp)

theorem power_ne_neg_one {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {x : ZMod p} (hx : IsSquare x) : x ^ ((p - 1) / 2) ≠ -1 := by
  have ho := (Fact.out : Nat.Prime p).odd_of_ne_two (by omega)
  obtain ⟨y,rfl⟩ := hx
  by_cases h : y = 0
  · simp [h, zero_pow (by omega : (p - 1) / 2 ≠ 0)]
  rw [← sq, ← pow_mul, show 2 * ((p - 1) / 2) = p - 1 by
    obtain ⟨k,hk⟩ := ho
    omega, ZMod.pow_card_sub_one_eq_one h]
  intro he
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_two, ← one_add_one_eq_two, ← eq_neg_iff_add_eq_zero]
    exact he
  exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hp)
    ((ZMod.natCast_eq_zero_iff _ _).mp h2)

end UnitDistance.MixedTower.Sieve
