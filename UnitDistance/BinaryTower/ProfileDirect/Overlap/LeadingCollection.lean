-- Specialized from UnitDistance.MixedTower.Overlap.LeadingCollection (see lean/NOTICE).
-- Adapted from UnitDistance.PairOverlapLeadingCollection (see lean/NOTICE).
module

public import UnitDistance.BinaryTower.ProfileDirect.Overlap.BetaLogMoments


@[expose] public section
set_option backward.privateInPublic true


/-! The leading term in the half-step monomial expansion. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped BigOperators
namespace UnitDistance.BinaryTower.ProfileDirect.Witness

def pairOverlapBetaLogMoment (i k : Fin 4) : ℝ :=
  (Complex.digamma ((s + (i : ℕ) / 2 : ℝ) : ℂ)).re +
    (Complex.digamma ((s + (k : ℕ) / 2 : ℝ) : ℂ)).re -
      2 * (Complex.digamma ((s + (i : ℕ) / 2 + (s + (k : ℕ) / 2) : ℝ) : ℂ)).re

def pairOverlapLeadingMean (i j k l : Fin 4) : ℝ :=
  Real.log (1/a) - Real.eulerMascheroniConstant -
    ((Complex.digamma (pairOverlapBetaExponent i k : ℂ)).re +
      (Complex.digamma (pairOverlapBetaExponent j l : ℂ)).re) / 2 -
        (pairOverlapBetaLogMoment i k + pairOverlapBetaLogMoment j l) / 2

def pairOverlapLeadingTotal : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
    ((pairOverlapPowerCoefficient i j : ℝ) * (pairOverlapPowerCoefficient k l : ℝ)) *
      (pairOverlapLeadingMean i j k l /
        (pairOverlapBetaExponent i k * pairOverlapBetaExponent j l))

end UnitDistance.BinaryTower.ProfileDirect.Witness
