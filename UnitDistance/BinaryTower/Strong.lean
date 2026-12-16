module

public import UnitDistance.BinaryTower.StrongStatement
public import UnitDistance.BinaryTower.CriticalLine
public import UnitDistance.BinaryTower.CyclingEnd

@[expose] public section

/-!
# Unit distances in the plane at exponent 1048048 / 1000000

The same arithmetic stages prove divergence of the normalized count and the
limsup bound. The sequence assertion uses an independent Mathlib-only statement.
-/

open Filter
open scoped Classical

namespace UnitDistance
open BinaryTower BinaryTower.Presentation

theorem BinaryTower.ProfileDirect.realized : ProfileDirect.Target := by
  choose K fld num alg gal h using fun k =>
    ProfileDirect.MarkStage.arithmetic_of_local k (Cycling.first_place k) (Cycling.second_place k)
  exact ProfileDirect.sequence_from_arithmetic K h BinaryTower.online

/-- There are arbitrarily large ordinary planar sets on which the number of
unordered unit-distance pairs grows faster than the 1.048048 power of the size. -/
theorem unit_distance_sequence_1048048 : planarSequence1048048 := by
  unfold planarSequence1048048
  rw [show ((1048048 / 1000000 : ℚ) : ℝ) = ProfileDirect.exponent by
    norm_num [ProfileDirect.exponent]]
  exact ProfileDirect.realized

/-- Equivalently, count unordered pairs directly in real coordinates. -/
theorem unit_distance_coordinates_1048048 :
    ∃ P : ℕ → Finset ProfileDirect.Exponent.Point,
      Tendsto (fun j => (P j).card) atTop atTop ∧
      Tendsto (fun j => ((ProfileDirect.Exponent.pairs (P j)).card : ℝ) /
        ((P j).card : ℝ) ^ (1.048048 : ℝ)) atTop atTop :=
  ProfileDirect.Exponent.as_written ProfileDirect.realized

/-- The real limsup of the logarithmic ratios in problem 84a. -/
theorem unit_distance_limsup_1048048 :
    (1.048048 : ℝ) ≤ limsup (fun n : ℕ =>
      Real.log (ProfileDirect.Exponent.u n : ℝ) / Real.log (n : ℝ)) atTop :=
  ProfileDirect.Exponent.lower_bound ProfileDirect.realized

end UnitDistance
