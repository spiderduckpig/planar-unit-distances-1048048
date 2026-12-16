module

public import UnitDistance.MixedTower.Bulk.Exceptions
public import UnitDistance.MixedTower.Detector.Exceptions
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Group.Nat.Defs

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# Exceptional norms and propagation to subfields

Every exception exceeds ten billion. Multiplication by the least
available base norm takes it past the cutoff. In an extension of
arbitrary relative degree even its square is already too large.
-/

namespace UnitDistance.MixedTower.Detector

def exceptions : List ℕ := Bulk.exceptions ++ squareExceptions

def exceptionIndices : Finset ℕ := (exceptions.map (fun q => q-2)).toFinset

theorem mem_exceptionIndices (n : ℕ) (h : n+2 ∈ exceptions) :
    n ∈ exceptionIndices := by
  rw [exceptionIndices,List.mem_toFinset]
  exact List.mem_map.mpr ⟨_,h,by omega⟩

theorem exception_floor {n : ℕ} (h : n ∈ exceptions) : 10000000000 ≤ n := by
  have he : exceptions.all (Nat.ble 10000000000) = true := by decide +kernel
  exact Nat.le_of_ble_eq_true (List.all_eq_true.mp he n h)

theorem no_exception_of_power {q d f : ℕ} (hq : 64 ≤ q) (hd : d ≤ f)
    (he : q^f ∉ exceptions) (hl : q^f < 150000000000) : q^d ∉ exceptions := by
  intro hx
  rcases hd.eq_or_lt with rfl|h
  · exact he hx
  have hh := Nat.pow_le_pow_right (by omega : 0 < q) h
  rw [pow_succ] at hh
  have hm := (Nat.mul_le_mul (exception_floor hx) hq).trans hh
  omega

theorem no_exception_below {q f : ℕ} (hf : 0 < f)
    (he : q^f ∉ exceptions) (hl : q^f < 150000000000) : q ∉ exceptions := by
  intro hx
  have hq := exception_floor hx
  exact no_exception_of_power (by omega) (show 1 ≤ f from hf) he hl (by simpa using hx)

end UnitDistance.MixedTower.Detector
