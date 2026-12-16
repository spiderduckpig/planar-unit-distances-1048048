module

public import UnitDistance.Target

@[expose] public section

namespace UnitDistance.Research
open Filter

/-- The exact sequence exponent in Chen–Wang v1, November 15, 2026. -/
def chenWangExponent : ℚ := 10431722305539701 / 10000000000000000

/-- Upper end of the 2026-11-15 enclosure for the zero of the published balanced margin. -/
def chenWangRootUpper : ℚ := 104317223055403600 / 100000000000000000

/-- Unordered Euclidean unit pairs among distinct points along one common sequence. -/
def SequenceLowerBound (a : ℚ) : Prop :=
  ∃ U : ℕ → Finset ℂ,
    Tendsto (fun j => (U j).card) atTop atTop ∧
    Tendsto (fun j => unitPairs (U j) / ((U j).card : ℝ) ^ (a : ℝ)) atTop atTop

/-- A submitted proof supplies both strict improvement and the planar construction. -/
def ImprovesChenWang (a : ℚ) : Prop := chenWangExponent < a ∧ SequenceLowerBound a

theorem naslund_lt_chenWang : 1043171 / 1000000 < chenWangExponent := by decide +kernel

theorem first_search_target_clears_interval : chenWangRootUpper < 1043173 / 1000000 := by
  decide +kernel

end UnitDistance.Research
