module

public import UnitDistance.BinaryTower.ProfileDirect.Numerics.PairMassData
public import UnitDistance.BinaryTower.ProfileDirect.Overlap.CoarseLower
public import UnitDistance.BinaryTower.MarginDirect

@[expose] public section

/-! Passing the literal integrals to the margin inequality. -/

namespace UnitDistance.BinaryTower.ProfileDirect.Witness.Bounds
set_option maxHeartbeats 3000000
noncomputable section

theorem normalizedPairOverlap_lower :
    (527059373/1000000 : ℝ) ≤ normalizedPairOverlap := by
  have h : pairOverlapNormalizedLower ≤ normalizedPairOverlap :=
    (le_div_iff₀ pairArchScale_pos).mpr UnitDistance.BinaryTower.ProfileDirect.Witness.Bounds.pairOverlap_lower
  norm_num [pairOverlapNormalizedLower] at h ⊢
  exact h

theorem normalizedPairMass_le : normalizedPairMass ≤ (67243445901/1000000000 : ℝ) := by
  rw [normalizedPairMass_eq_betaIntegral]
  have h := MassCert.pairMassBetaIntegral_le_massUpper
  norm_num [MassCert.massUpper] at h ⊢
  linarith

theorem functional_eq :
    JPair = Analytic.D18.functional normalizedPairOverlap normalizedPairMass := by
  have he : increment = Analytic.D18.increment := by norm_num [increment,Analytic.D18.increment]
  have hq : s*p-1 = Analytic.D18.q := by
    unfold p Analytic.D18.q Analytic.D18.p Analytic.D18.exponent
    rw [he]
    rfl
  have ha : Real.log a = -Real.log 11025 := by rw [a,one_div,Real.log_inv]
  rw [JPair_eq_normalized,Analytic.D18.functional,Analytic.D18.exponent,hq,ha,he]
  ring

theorem pair_score : (12249669172/10^10 : ℝ) ≤ JPair := by
  rw [functional_eq]
  exact Analytic.D18.pair_lower normalizedPairOverlap_lower normalizedPairMass_pos normalizedPairMass_le

theorem geometric_margin {tail : ℝ} (ht : tail ≤ Analytic.D18.conservativeTail) :
    (1/10^8 : ℝ) < Analytic.D18.margin JPair tail :=
  Analytic.D18.positive pair_score ht

end
end UnitDistance.BinaryTower.ProfileDirect.Witness.Bounds
