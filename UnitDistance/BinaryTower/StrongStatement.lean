module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Filter.AtTopBot.Tendsto

@[expose] public section

/-! A statement using only Mathlib. The count divides by two for unordered
pairs. The complex plane carries its usual Euclidean distance. -/

open Filter
open scoped Classical

def UnitDistance.planarSequence1048048 : Prop :=
  ∃ U : ℕ → Finset ℂ,
    Tendsto (fun j => (U j).card) atTop atTop ∧
    Tendsto (fun j =>
      ((((U j ×ˢ U j).filter (fun e => dist e.1 e.2 = 1)).card : ℝ) / 2) /
        ((U j).card : ℝ) ^ ((1048048 / 1000000 : ℚ) : ℝ)) atTop atTop
