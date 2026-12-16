module

public import UnitDistance.MixedTower.Sieve.Powers
public import UnitDistance.MixedTower.Sieve.Congruence
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Small splitting primes

A certificate gives a divisor, a failed square test for a root defining
the octic field, or a failed square test for one of the eleven S-units.
-/

namespace UnitDistance.MixedTower.Sieve

def checkFrame (p i r u v : ℕ) : Bool :=
  (i*i+1) % p == 0 && r*r % p == 15 % p &&
  u*u % p == (45+12*r) % p && (v*v+12*r) % p == 45 % p &&
  u*v % p == 3*i*r % p

theorem checkFrame_sound {p i r u v : ℕ} (h : checkFrame p i r u v) :
    Frame (i : ZMod p) r u v := by
  simp only [checkFrame, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := h
  constructor
  · rw [eq_neg_iff_add_eq_zero]
    simpa [sq, ZMod.natCast_mod] using congrArg (Nat.cast : ℕ → ZMod p) h1
  · simpa [sq, ZMod.natCast_mod] using congrArg (Nat.cast : ℕ → ZMod p) h2
  · simpa [sq, ZMod.natCast_mod] using congrArg (Nat.cast : ℕ → ZMod p) h3
  · rw [eq_sub_iff_add_eq]
    simpa [sq, ZMod.natCast_mod] using congrArg (Nat.cast : ℕ → ZMod p) h4
  · simpa [ZMod.natCast_mod] using congrArg (Nat.cast : ℕ → ZMod p) h5

def symbol (p a : ℕ) := power p a 21 ((p - 1) / 2)

theorem symbol_cast {p a : ℕ} (h : p < 4194304) :
    (symbol p a : ZMod p) = (a : ZMod p) ^ ((p - 1) / 2) :=
  power_cast p a _ _ (by omega)

theorem cast_sub_one {p : ℕ} (hp : 0 < p) : ((p - 1 : ℕ) : ZMod p) = -1 := by
  rw [Nat.cast_sub hp, ZMod.natCast_self, Nat.cast_one, zero_sub]

theorem nonsquare {p a : ℕ} [Fact p.Prime] (hp : 7 < p) (hb : p < 3500000)
    (h : symbol p a = p - 1) : ¬IsSquare (a : ZMod p) := by
  intro hs
  apply power_ne_neg_one (by omega) hs
  rw [← symbol_cast (by omega : p < 4194304), h, cast_sub_one (by omega)]

inductive Reject where
  | one
  | factor (d : ℕ)
  | root (r : ℕ)
  | row (j : Fin 11) (i r u v : ℕ)

def Reject.ok (p : ℕ) : Reject → Bool
  | .one => p == 1
  | .factor d => 1 < d && d < p && p % d == 0
  | .root r => r*r % p == 15 % p && symbol p (45 + 12 * r) == p - 1
  | .row j i r u v => checkFrame p i r u v && symbol p (value p i r u v j) == p - 1

/-- Squares in the elementary extension, for every choice of the octic frame. -/
structure Split (R : Type*) [CommRing R] : Prop where
  m1 : IsSquare (-1 : R)
  m2 : IsSquare (-2 : R)
  p3 : IsSquare (3 : R)
  p5 : IsSquare (5 : R)
  root : ∀ r : R, r ^ 2 = 15 → IsSquare (45 + 12*r)
  rows : ∀ i r u v : R, Frame i r u v → ∀ j, IsSquare (rad j i r u v)

theorem Reject.sound {p : ℕ} (hp : p.Prime) (hl : 7 < p) (hb : p < 3500000)
    (c : Reject) (hc : Reject.ok p c) (hs : Split (ZMod p)) : False := by
  let : Fact p.Prime := ⟨hp⟩
  cases c with
  | one => simp [ok] at hc; omega
  | factor d =>
    simp only [ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hc.2) with h|h <;> omega
  | root r =>
    simp only [ok, Bool.and_eq_true, beq_iff_eq] at hc
    have hr : (r : ZMod p) ^ 2 = 15 := by
      simpa [sq, ZMod.natCast_mod] using congrArg (Nat.cast : ℕ → ZMod p) hc.1
    exact nonsquare hl hb hc.2 (by simpa using hs.root _ hr)
  | row j i r u v =>
    simp only [ok, Bool.and_eq_true, beq_iff_eq] at hc
    apply nonsquare hl hb hc.2
    rw [value_cast _ _ _ _ _ hp.pos]
    exact hs.rows _ _ _ _ (checkFrame_sound hc.1) j

end UnitDistance.MixedTower.Sieve
