module

public import UnitDistance.BinaryTower.RawEval
public import UnitDistance.BinaryTower.Anchors

/-! Ordered words of the two exceptional Taylor labels through degree three.
The unrolled recursion keeps two copies of one of the cubic words. -/

@[expose] public section

namespace UnitDistance.BinaryTower.Presentation.Cycling
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

open scoped TensorProduct Classical
open Slope Slope.Weights Module Finset
noncomputable section

namespace Cubic

open Trace.Raw Trace.Raw.Code

theorem square_words :
    (raw 34 (2^3) 16 3).map letters = [[3,3], [2,3,2], [3,2,2]] := by
  decide +kernel

theorem cubic_words :
    (raw 114 (2^5) 56 3).map letters =
      [[3,4,5], [5,3,4], [3,5,4], [5,3,4], [4,5,3], [5,4,3]] := by
  decide +kernel

variable {R : Type} [Ring R] {W : ℕ → AddSubgroup R} {x : ℕ → R}

theorem decode (x : ℕ → R) (p : Trace.Poly) :
    evaluate x p = ((p.map letters).map fun l => (l.map x).prod).sum := by
  rw [List.map_map]
  rfl

variable [CharP R 2] (g : Weights W x)
include g

theorem square_scale :
    x 3*x 3 + (x 2*x 3*x 2 + x 3*x 2*x 2) - atScale x 3 0 2 ∈ W 4 := by
  have h := raw_value g 3 16 3 34 (by decide) (by decide)
  rw [qc_value x (by decide : 0 < (2:ℕ)^3),decode,square_words] at h
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,List.sum_cons,
    List.sum_nil,mul_one,add_zero,← mul_assoc] at h
  exact h

theorem cubic_scale :
    x 3*x 4*x 5 + (x 3*x 5*x 4 + (x 4*x 5*x 3 + x 5*x 4*x 3)) -
      atScale x 3 2 7 ∈ W 4 := by
  have h := raw_value g 5 56 3 114 (by decide) (by decide)
  rw [qc_value x (by decide : 0 < (2:ℕ)^5),decode,cubic_words] at h
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,List.sum_cons,
    List.sum_nil,mul_one,add_zero,← mul_assoc] at h
  rw [add_left_comm (x 5*x 3*x 4) (x 3*x 5*x 4),
    ← add_assoc (x 5*x 3*x 4),twice,zero_add] at h
  exact h

end Cubic
end

end UnitDistance.BinaryTower.Presentation.Cycling
