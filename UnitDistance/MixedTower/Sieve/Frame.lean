module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Coordinates for the octic base and its eleven square classes

The order of the rows is the one in experiments/quaternion_primes.gp.
Multiplication by 12 gives 144 times the original S-unit and preserves
the square class away from 2 and 3.
-/

namespace UnitDistance.MixedTower.Sieve

variable {R S : Type*} [CommRing R] [CommRing S]

structure Frame (i r u v : R) : Prop where
  i_sq : i ^ 2 = -1
  r_sq : r ^ 2 = 15
  u_sq : u ^ 2 = 45 + 12 * r
  v_sq : v ^ 2 = 45 - 12 * r
  uv : u * v = 3 * i * r

def rad (j : Fin 11) (i r u v : R) : R :=
  12 * match j.val with
    | 0 => -6 - 6 * r + 2 * v - 2 * i * u
    | 1 => -6 * i - 6 * i * r - 2 * u - 2 * i * v
    | 2 => 6 - 6 * r + 2 * u + 2 * i * v
    | 3 => 12 * i
    | 4 => -3 - 12 * i + 6 * r + 3 * i * r + u - 3 * v - 2 * i * v
    | 5 => -3 - 15 * i + 3 * r + 3 * i * r - u - v + i * u - i * v
    | 6 => -15 - 3 * i - 3 * r - 3 * i * r + u - v + i * u + i * v
    | 7 => 6 - 6 * i + 2 * u + 2 * i * v
    | 8 => -9 * i - 3 * r + 2 * u + 2 * v + i * u - i * v
    | 9 => -27 - 6 * i + 3 * i * r - u + 3 * v + 2 * i * v
    | _ => 27 + 24 * i - 6 * r - 3 * i * r + u + 5 * v - 2 * i * u + 4 * i * v

variable {i r u v : R}

theorem Frame.map (h : Frame i r u v) (f : R →+* S) :
    Frame (f i) (f r) (f u) (f v) := by
  constructor
  · simpa [map_ofNat] using congrArg f h.i_sq
  · simpa [map_ofNat] using congrArg f h.r_sq
  · simpa [map_ofNat] using congrArg f h.u_sq
  · simpa [map_ofNat] using congrArg f h.v_sq
  · simpa [map_ofNat] using congrArg f h.uv

theorem map_rad (f : R →+* S) (j : Fin 11) (i r u v : R) :
    f (rad j i r u v) = rad j (f i) (f r) (f u) (f v) := by
  fin_cases j <;> simp [rad, map_ofNat]

end UnitDistance.MixedTower.Sieve
