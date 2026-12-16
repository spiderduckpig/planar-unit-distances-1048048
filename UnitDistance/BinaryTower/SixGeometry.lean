module

public import UnitDistance.BinaryTower.ProfileSix.Numerics.PairMassData
public import UnitDistance.BinaryTower.Profile.Overlap.CoarseLower
public import UnitDistance.BinaryTower.MarginSix

@[expose] public section

/-! Passing the literal integrals to the margin inequality. -/

namespace UnitDistance.BinaryTower.ProfileSix.Witness.Bounds
set_option maxHeartbeats 3000000
noncomputable section

theorem normalizedPairOverlap_lower :
    (36894257/10^5 : ℝ) ≤ normalizedPairOverlap := by
  have h : pairOverlapNormalizedLower ≤ normalizedPairOverlap :=
    (le_div_iff₀ pairArchScale_pos).mpr UnitDistance.BinaryTower.Profile.Witness.Bounds.pairOverlap_lower
  norm_num [pairOverlapNormalizedLower] at h ⊢
  exact h

theorem normalizedPairMass_le : normalizedPairMass ≤ (45825163244 / 10^9 : ℝ) := by
  rw [normalizedPairMass_eq_betaIntegral]
  have h := MassCert.pairMassBetaIntegral_le_massUpper
  norm_num [MassCert.massUpper] at h ⊢
  exact h

theorem functional_eq :
    JPair = Analytic.Six.functional normalizedPairOverlap normalizedPairMass := by
  have he : increment = Analytic.Six.increment := by norm_num [increment,Analytic.Six.increment]
  have hq : s*p-1 = Analytic.Six.q := by
    unfold p Analytic.Six.q Analytic.Six.p Analytic.Six.exponent
    rw [he]
    rfl
  have ha : Real.log a = -Real.log 14914 := by rw [a,one_div,Real.log_inv]
  rw [JPair_eq_normalized,Analytic.Six.functional,Analytic.Six.exponent,hq,ha,he]
  ring

theorem pair_score : (12638581/10^7 : ℝ) ≤ JPair := by
  rw [functional_eq]
  exact Analytic.Six.pair_lower normalizedPairOverlap_lower normalizedPairMass_pos normalizedPairMass_le

theorem geometric_margin {tail : ℝ} (ht : tail ≤ Analytic.Six.conservativeTail) :
    (28/10^6 : ℝ) < Analytic.Six.margin JPair tail :=
  Analytic.Six.positive pair_score ht

end
end UnitDistance.BinaryTower.ProfileSix.Witness.Bounds
