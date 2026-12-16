module

public import UnitDistance.BinaryTower.Constants

@[expose] public section

/-! Rational certificates for the width-two shell at norm 729. -/
namespace UnitDistance.BinaryTower.ProfileDirect.Shell
open UnitDistance.Sqrt241.Numerics Analytic
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

theorem edge_bound :
    (766/10^6 : ℝ) ^ (2 / (1+48048/10^6) : ℝ) ≤ 1132776/10^12 := by
  have h := rpow_le_of_logs (y := 766/10^6) (e := 2 / (1+48048/10^6))
    (U := 1132776/10^12) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h
  exact h

theorem corner_bound :
    (3/10^7 : ℝ) ^ (2 / (1+48048/10^6) : ℝ) ≤ 35673/10^17 := by
  have h := rpow_le_of_logs (y := 3/10^7) (e := 2 / (1+48048/10^6))
    (U := 35673/10^17) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h
  exact h

theorem log_energy :
    (11007702918/10^10 : ℝ) ≤ Real.log (3006481/10^6) := by
  have h := log_ge_of_le_logLo (y := 3006481/10^6) (lo := 11007702918/10^10)
    (by norm_num) (by decide +kernel)
  push_cast at h
  exact h

theorem log_mass :
    Real.log (1001649511/10^9) ≤ (1648153/10^9 : ℝ) := by
  have h := log_le_of_logHi_le (y := 1001649511/10^9) (hi := 1648153/10^9)
    (by norm_num) (by decide +kernel)
  push_cast at h
  exact h

/-- Uniform gain per degree after normalization at one pair per eighteen. -/
theorem gain {δ M J : ℝ} (hδ : 0 ≤ δ) (hu : δ ≤ 48048/10^6)
    (hm : M = 1 + 1456 * (766/10^6 : ℝ) ^ (2 / (1+δ)) +
      529984 * (3/10^7 : ℝ) ^ (2 / (1+δ))) (hp : 0 < M)
    (hj : 3006481/10^6 ≤ J) :
    Real.log 3 + 18 * (23925/10^9) ≤ Real.log J - (1+δ)*Real.log M := by
  have he : (2 / (1+48048/10^6) : ℝ) ≤ 2 / (1+δ) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have ha : (766/10^6 : ℝ) ^ (2 / (1+δ)) ≤ 1132776/10^12 :=
    (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) he).trans edge_bound
  have hb : (3/10^7 : ℝ) ^ (2 / (1+δ)) ≤ 35673/10^17 :=
    (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) he).trans corner_bound
  have hm' : Real.log M ≤ 1648153/10^9 :=
    (Real.log_le_log hp (show M ≤ 1001649511/10^9 by linarith only [hm,ha,hb])).trans log_mass
  have hj' := log_energy.trans (Real.log_le_log (by norm_num) hj)
  have hu' := mul_le_mul_of_nonneg_left hm' (show 0 ≤ 1+δ by linarith)
  linarith only [hu',hu,hj',log_three.2]

end
end UnitDistance.BinaryTower.ProfileDirect.Shell
