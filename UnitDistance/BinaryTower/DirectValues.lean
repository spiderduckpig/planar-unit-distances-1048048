module

public import UnitDistance.BinaryTower.DirectRawValue
public import UnitDistance.BinaryTower.DirectRules
public import UnitDistance.BinaryTower.DirectNodes.Result

@[expose] public section

/-! All fifteen normalized templates, with individual degree bounds
as required by the integer-indexed identities. -/
namespace UnitDistance.BinaryTower.DirectCode.Wide
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open Trace (Poly Block)
open Trace.Raw

open Trace.Raw.Code Slope
set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

theorem aligned_all : (List.range 15).all (aligned memo rules) = true := by
  decide +kernel

theorem aligned_at (i : ℕ) (hi : i < 15) : aligned memo rules i = true :=
  List.all_eq_true.mp aligned_all i (List.mem_range.mpr hi)

theorem coefficient {A : Type} [Ring A] [CharP A 2]
    {W : ℕ → AddSubgroup A} {x : ℕ → A} (g : Weights W x) (i : ℕ) (hi : i < 15) :
    evaluate (fun a => x (center i - a)) (pieces rules i (cap i)) -
      value (series x) (2^(center i)) (index i) ∈ W (cap i+1) :=
  value_eq correct (aligned_at i hi) g

theorem parameters :
    (List.range 15).all (fun i =>
      decide (0 < (datum i).2 ∧ (datum i).1 ≤ 16 ∧ cap i ≤ 10 ∧ degree i ≤ cap i ∧
        (i = 0 ∨ ones (datum i).2 = degree i))) = true := by decide +kernel

end UnitDistance.BinaryTower.DirectCode.Wide
