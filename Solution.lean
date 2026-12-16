module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import UnitDistance.BinaryTower.Strong

@[expose] public section

/-!
# A lower bound of 1.048048 for the planar unit-distance exponent

There are finite sets in the ordinary Euclidean plane with sizes tending to
infinity along a sequence. The number of unordered unit-distance pairs divided
by the size raised to 1048048/1000000 tends to infinity along that same sequence.

We identify the plane with the complex numbers. The filtered product contains
both orders of each pair. A point has distance zero from itself. Dividing by
two therefore counts each unordered pair once.

This gives a lower bound of 1.048048 for the limsup of log u(n) / log n, where
u(n) is the maximum number of such pairs among n points. No additional
mathematical hypotheses are required. Intervening sizes may behave differently.
-/

open Filter
open scoped Classical

theorem PlanarUnitDistance84.sequence :
    ∃ U : ℕ → Finset ℂ,
      Tendsto (fun j => (U j).card) atTop atTop ∧
      Tendsto (fun j =>
        ((((U j ×ˢ U j).filter (fun e => dist e.1 e.2 = 1)).card : ℝ) / 2) /
          ((U j).card : ℝ) ^ ((1048048 / 1000000 : ℚ) : ℝ)) atTop atTop :=
  UnitDistance.unit_distance_sequence_1048048
