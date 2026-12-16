module

public import UnitDistance.BinaryTower.Constants

@[expose] public section

/-!
# Margins for the rescaled cubic profile

The two integral estimates are explicit inputs. The norm threshold is
1700². With this choice the tail inequality can discard the nonnegative
Euler constant, and a two-interval estimate suffices for unmarked places.
-/

namespace UnitDistance.BinaryTower.Analytic.Six
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

theorem log_mass6 :
    (382483335603/10^11 : ℝ) ≤ Real.log (45825163244/10^9) ∧ Real.log (45825163244/10^9) ≤ (382483335608/10^11 : ℝ) := by
  have h := enclose (45825163244/10^9) (382483335603/10^11) (382483335608/10^11) (by decide +kernel)
  push_cast at h
  exact h

theorem log_q6 :
    (16906387253/10^11 : ℝ) ≤ Real.log (12391543/10464100) ∧ Real.log (12391543/10464100) ≤ (16906387258/10^11 : ℝ) := by
  have h := enclose (12391543/10464100) (16906387253/10^11) (16906387258/10^11) (by decide +kernel)
  push_cast at h
  exact h

theorem log_fourier6 :
    (-336101559205/10^11 : ℝ) ≤ Real.log (347/10000) ∧ Real.log (347/10000) ≤ (-336101559200/10^11 : ℝ) := by
  have h := enclose (347/10000) (-336101559205/10^11) (-336101559200/10^11) (by decide +kernel)
  push_cast at h
  exact h

def increment : ℝ := 4641 / 100000
def exponent : ℝ := 1 + increment
def s : ℝ := 22855643 / 20000000
def p : ℝ := 2/exponent
def q : ℝ := s*p-1
def ℓ : ℝ :=
  Real.log 44642894021286606693236521 / 24 +
    (1 + (25/19 + 182/115 + 2*(128/81))/4 + 1/10^8) * Real.log 2
def period : ℝ := (4*Real.log 2401 + Real.log 14641)/24

def marked : ℝ :=
  (2*Real.log 3 + Real.log 2 + 2*Real.log (2400/2401) + Real.log (14640/14641))/24 -
  increment*period

def unitGain (x : ℝ) := Real.log 2 - increment*Real.log x + Real.log (1-1/x)
def conservativeTail : ℝ :=
  (ℓ - (Real.log 8 + Real.log Real.pi))/2 / (1700 * Real.log 2890000)

def functional (overlap mass : ℝ) : ℝ :=
  Real.log overlap + 2*exponent*Real.log q -
    2*increment*(Real.log Real.pi + Real.log 14914) - exponent*Real.log mass

def margin (J tail : ℝ) : ℝ :=
  (1-increment)*Real.log 2 + (Real.log Real.pi + J)/2 +
    marked - (1/2-increment)*ℓ - tail

theorem exponent_eq : exponent = 104641/100000 := by norm_num [exponent,increment]
theorem p_eq : p = 200000/104641 := by norm_num [p,exponent_eq]
theorem q_eq : q = 12391543/10464100 := by norm_num [q,s,p_eq]

theorem disc : 420393722 / 10^8 < ℓ ∧ ℓ < 420393723 / 10^8 := by
  unfold ℓ
  constructor <;> linarith [log_base.1,log_base.2,log_two.1,log_two.2]

theorem finite_period : 169692264 / 10^8 < period ∧ period < 169692265 / 10^8 := by
  unfold period
  constructor <;> linarith [log_n7.1,log_n7.2,log_n11.1,log_n11.2]

theorem marked_lower : (4164041/10^8 : ℝ) < marked := by
  unfold marked increment
  linarith [log_three.1, log_two.1, log_r7.1, log_r11.1,finite_period.2]

theorem extras {x : ℝ} (h₀ : 49 ≤ x) (h₁ : x ≤ 2890000) :
    (1/500 : ℝ) < unitGain x := by
  unfold unitGain increment
  rcases le_total x 2000 with hx|hx
  · have he := Real.log_le_log (show (0:ℝ) < 48/49 by norm_num)
      (show 48/49 ≤ 1-1/x by
        have := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 49) h₀
        linarith)
    have hu := Real.log_le_log (by linarith : 0 < x) hx
    linarith [log_small.1,log_two.1,log_split.2]
  · have he := Real.log_le_log (show (0:ℝ) < 1999/2000 by norm_num)
      (show 1999/2000 ≤ 1-1/x by
        have := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2000) hx
        linarith)
    have hu := Real.log_le_log (by linarith : 0 < x) h₁
    linarith [log_large.1,log_two.1,log_limit.2]

theorem tail_lt : conservativeTail < 2/10^5 := by
  unfold conservativeTail
  apply (div_lt_iff₀ (by linarith [log_limit.1] : (0:ℝ) < 1700*Real.log 2890000)).mpr
  linarith [disc.2,log_scale8.1,log_pi.1,log_limit.1]

theorem pair_lower {O M : ℝ} (ho : 36894257/10^5 ≤ O) (hm₀ : 0 < M)
    (hm : M ≤ 45825163244/10^9) : (12638581/10^7 : ℝ) ≤ functional O M := by
  have h1 := log_overlap.1.trans (Real.log_le_log (by norm_num) ho)
  have h2 := (Real.log_le_log hm₀ hm).trans log_mass6.2
  unfold functional
  rw [q_eq,exponent_eq,increment]
  linarith [log_q6.1,log_pi.2,log_scale.2]

theorem positive {J tail : ℝ} (hj : 12638581/10^7 ≤ J) (ht : tail ≤ conservativeTail) :
    (28/10^6 : ℝ) < margin J tail := by
  unfold margin increment
  linarith [log_two.1,log_pi.1,marked_lower,disc.2,tail_lt]

theorem from_integrals {O M tail : ℝ} (ho : 36894257/10^5 ≤ O) (hm₀ : 0 < M)
    (hm : M ≤ 45825163244/10^9) (ht : tail ≤ conservativeTail) :
    (28/10^6 : ℝ) < margin (functional O M) tail :=
  positive (pair_lower ho hm₀ hm) ht

theorem fourier_gap :
    Real.log 4 + 2*Real.log 5 + 2 < 210*Real.exp (period/2-ℓ) := by
  have he : Real.log (347/10000) < period/2-ℓ := by
    linarith [log_fourier6.2,finite_period.1,disc.2]
  have hu := Real.exp_lt_exp.mpr he
  rw [Real.exp_log (by norm_num : (0:ℝ) < 347/10000)] at hu
  linarith [log_mf.2,log_five.2]

theorem auxiliary :
    0 < Real.log 2 - ℓ + period +
      (2*(Real.log Real.pi+Real.log 14914-Real.log q) - p*Real.log (401/100))/2 := by
  rw [p_eq,q_eq]
  linarith [log_two.1,disc.2,finite_period.1,log_pi.1,log_scale.1,log_q6.2,log_arch.2]

end
end UnitDistance.BinaryTower.Analytic.Six
