module

public import UnitDistance.BinaryTower.Constants

@[expose] public section

/-!
# A single norm-729 mark and the direct pair profile

The shift uses the actual factor two per complex place. The margin
uses the residual Euler cost after positive shell weights from norm
1300² through 7000².
-/
namespace UnitDistance.BinaryTower.Analytic.D18
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

theorem log_mass18 :
    (420831955499/10^11 : ℝ) ≤ Real.log (67243445901/1000000000) ∧ Real.log (67243445901/1000000000) ≤ (420831955504/10^11 : ℝ) := by
  have h := enclose (67243445901/1000000000) (420831955499/10^11) (420831955504/10^11) (by decide +kernel)
  push_cast at h
  exact h

theorem log_q18 :
    (17777454688/10^11 : ℝ) ≤ Real.log (1251952/1048048) ∧ Real.log (1251952/1048048) ≤ (17777454693/10^11 : ℝ) := by
  have h := enclose (1251952/1048048) (17777454688/10^11) (17777454693/10^11) (by decide +kernel)
  push_cast at h
  exact h

theorem log_base18 :
    (4131210460299/10^11 : ℝ) ≤ Real.log (874216632400287967) ∧ Real.log (874216632400287967) ≤ (4131210460304/10^11 : ℝ) := by
  have h := enclose (874216632400287967) (4131210460299/10^11) (4131210460304/10^11) (by decide +kernel)
  push_cast at h
  exact h

theorem log_scale18 :
    (930792070029/10^11 : ℝ) ≤ Real.log (11025) ∧ Real.log (11025) ≤ (930792070034/10^11 : ℝ) := by
  have h := enclose (11025) (930792070029/10^11) (930792070034/10^11) (by decide +kernel)
  push_cast at h
  exact h

theorem log_overlap18 :
    (626731320441/10^11 : ℝ) ≤ Real.log (527059373/1000000) ∧ Real.log (527059373/1000000) ≤ (626731320446/10^11 : ℝ) := by
  have h := enclose (527059373/1000000) (626731320441/10^11) (626731320446/10^11) (by decide +kernel)
  push_cast at h
  exact h

theorem log_mark18 :
    (659167373198/10^11 : ℝ) ≤ Real.log (729) ∧ Real.log (729) ≤ (659167373203/10^11 : ℝ) := by
  have h := enclose (729) (659167373198/10^11) (659167373203/10^11) (by decide +kernel)
  push_cast at h
  exact h

theorem log_frac18 :
    (-137268384/10^11 : ℝ) ≤ Real.log (728/729) ∧ Real.log (728/729) ≤ (-137268379/10^11 : ℝ) := by
  have h := enclose (728/729) (-137268384/10^11) (-137268379/10^11) (by decide +kernel)
  push_cast at h
  exact h

theorem log_fourier18 :
    (-377313100659/10^11 : ℝ) ≤ Real.log (2298/100000) ∧ Real.log (2298/100000) ≤ (-377313100654/10^11 : ℝ) := by
  have h := enclose (2298/100000) (-377313100659/10^11) (-377313100654/10^11) (by decide +kernel)
  push_cast at h
  exact h

theorem log_small18 :
    (-40546510813/10^11 : ℝ) ≤ Real.log (2/3) ∧ Real.log (2/3) ≤ (-40546510808/10^11 : ℝ) := by
  have h := enclose (2/3) (-40546510813/10^11) (-40546510808/10^11) (by decide +kernel)
  push_cast at h
  exact h

theorem log_split18 :
    (570378247463/10^11 : ℝ) ≤ Real.log (300) ∧ Real.log (300) ≤ (570378247468/10^11 : ℝ) := by
  have h := enclose (300) (570378247463/10^11) (570378247468/10^11) (by decide +kernel)
  push_cast at h
  exact h

theorem log_limit18 :
    (1434023908687/10^11 : ℝ) ≤ Real.log (1690000) ∧ Real.log (1690000) ≤ (1434023908692/10^11 : ℝ) := by
  have h := enclose (1690000) (1434023908687/10^11) (1434023908692/10^11) (by decide +kernel)
  push_cast at h
  exact h

theorem log_large18 :
    (-333890129/10^11 : ℝ) ≤ Real.log (299/300) ∧ Real.log (299/300) ≤ (-333890124/10^11 : ℝ) := by
  have h := enclose (299/300) (-333890129/10^11) (-333890124/10^11) (by decide +kernel)
  push_cast at h
  exact h

theorem log_packing18 :
    (40546510808/10^11 : ℝ) ≤ Real.log (3/2) ∧ Real.log (3/2) ≤ (40546510813/10^11 : ℝ) := by
  have h := enclose (3/2) (40546510808/10^11) (40546510813/10^11) (by decide +kernel)
  push_cast at h
  exact h

def increment : ℝ := 48048 / 1000000
def exponent : ℝ := 1 + increment
def s : ℝ := 23 / 20
def p : ℝ := 2/exponent
def q : ℝ := s*p-1
def ℓ : ℝ :=
  Real.log 874216632400287967 / 18 +
    (1 + (8*(3482793/2097151) + 10*(108713/65535))/18 + 1/10^8) * Real.log 2
def period : ℝ := (2*Real.log 729)/18
def marked : ℝ := (Real.log 3 + Real.log (728/729))/18 - increment*period + 23925/10^9

def unitGain (x : ℝ) := Real.log 2 - increment*Real.log x + Real.log (1-1/x)
def conservativeTail : ℝ := 138/10^8

def functional (overlap mass : ℝ) : ℝ :=
  Real.log overlap + 2*exponent*Real.log q -
    2*increment*(Real.log Real.pi + Real.log 11025) - exponent*Real.log mass

def margin (J tail : ℝ) : ℝ :=
  (1-increment)*Real.log 2 + (Real.log Real.pi + J)/2 +
    marked - (1/2-increment)*ℓ - tail

theorem exponent_eq : exponent = 1048048/1000000 := by norm_num [exponent,increment]
theorem p_eq : p = 2000000/1048048 := by norm_num [p,exponent_eq]
theorem q_eq : q = 1251952/1048048 := by norm_num [q,s,p_eq]

theorem disc : 413867076 / 10^8 < ℓ ∧ ℓ < 413867079 / 10^8 := by
  unfold ℓ
  constructor <;> linarith [log_two.1,log_two.2,log_base18.1,log_base18.2]

theorem finite_period : 73240818 / 10^8 < period ∧ period < 73240820 / 10^8 := by
  unfold period
  constructor <;> linarith [log_mark18.1,log_mark18.2]

theorem marked_lower : (25790931/10^9 : ℝ) < marked := by
  unfold marked increment
  linarith [log_three.1,log_frac18.1,finite_period.2]

theorem extras {x : ℝ} (h₀ : 3 ≤ x) (h₁ : x ≤ 1690000) :
    (1/3000 : ℝ) < unitGain x := by
  unfold unitGain increment
  rcases le_total x 300 with hx|hx
  · have he := Real.log_le_log (show (0:ℝ) < 2/3 by norm_num)
      (show 2/3 ≤ 1-1/x by
        have := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3) h₀
        linarith)
    have hu := Real.log_le_log (by linarith : 0 < x) hx
    linarith [log_small18.1,log_two.1,log_split18.2]
  · have he := Real.log_le_log (show (0:ℝ) < 299/300 by norm_num)
      (show 299/300 ≤ 1-1/x by
        have := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 300) hx
        linarith)
    have hu := Real.log_le_log (by linarith : 0 < x) h₁
    linarith [log_large18.1,log_two.1,log_limit18.2]

theorem tail_lt : conservativeTail ≤ 138/10^8 := le_rfl

theorem pair_lower {O M : ℝ} (ho : 527059373/1000000 ≤ O) (hm₀ : 0 < M)
    (hm : M ≤ 67243445901/1000000000) : (12249669172/10^10 : ℝ) ≤ functional O M := by
  have h1 := log_overlap18.1.trans (Real.log_le_log (by norm_num) ho)
  have h2 := (Real.log_le_log hm₀ hm).trans log_mass18.2
  unfold functional
  rw [q_eq,exponent_eq,increment]
  linarith [log_q18.1,log_pi.2,log_scale18.2]

theorem positive {J tail : ℝ} (hj : 12249669172/10^10 ≤ J) (ht : tail ≤ conservativeTail) :
    (1/10^8 : ℝ) < margin J tail := by
  unfold margin increment
  linarith [log_two.1,log_pi.1,marked_lower,disc.2,tail_lt]

theorem from_integrals {O M tail : ℝ} (ho : 527059373/1000000 ≤ O) (hm₀ : 0 < M)
    (hm : M ≤ 67243445901/1000000000) (ht : tail ≤ conservativeTail) :
    (1/10^8 : ℝ) < margin (functional O M) tail :=
  positive (pair_lower ho hm₀ hm) ht

theorem fourier_gap :
    Real.log 2 + 2*Real.log 5 + 407/1000 < 188*Real.exp (period/2-ℓ) := by
  have he : Real.log (2298/100000) < period/2-ℓ := by
    linarith [log_fourier18.2,finite_period.1,disc.2]
  have hu := Real.exp_lt_exp.mpr he
  rw [Real.exp_log (by norm_num : (0:ℝ) < 2298/100000)] at hu
  linarith [log_two.2,log_five.2]

theorem auxiliary :
    0 < Real.log 2 - ℓ + period +
      (2*(Real.log Real.pi+Real.log 11025-Real.log q) - p*Real.log (401/100))/2 := by
  rw [p_eq,q_eq]
  linarith [log_two.1,disc.2,finite_period.1,log_pi.1,log_scale18.1,log_q18.2,log_arch.2]

end
end UnitDistance.BinaryTower.Analytic.D18
