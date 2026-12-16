module

public import UnitDistance.Sqrt241.Numerics.RatLog

@[expose] public section

/-! Rational enclosures used in the geometric calculation. -/
namespace UnitDistance.BinaryTower.Analytic
open UnitDistance.Sqrt241.Numerics
set_option maxHeartbeats 2000000

theorem enclose (q l u : ℚ) (h : 0 < q ∧ l ≤ logLo q ∧ logHi q ≤ u) :
    (l:ℝ) ≤ Real.log q ∧ Real.log q ≤ (u:ℝ) :=
  ⟨log_ge_of_le_logLo h.1 h.2.1, log_le_of_logHi_le h.1 h.2.2⟩

theorem log_two :
    (69314718053/10^11 : ℝ) ≤ Real.log (2) ∧ Real.log (2) ≤ (69314718058/10^11 : ℝ) := by
  have h := enclose (2) (69314718053/10^11) (69314718058/10^11) (by decide +kernel)
  push_cast at h
  exact h

theorem log_three :
    (109861228864/10^11 : ℝ) ≤ Real.log (3) ∧ Real.log (3) ≤ (109861228869/10^11 : ℝ) := by
  have h := enclose (3) (109861228864/10^11) (109861228869/10^11) (by decide +kernel)
  push_cast at h
  exact h

theorem log_base :
    (5906073737803/10^11 : ℝ) ≤ Real.log (44642894021286606693236521) ∧ Real.log (44642894021286606693236521) ≤ (5906073737808/10^11 : ℝ) := by
  have h := enclose (44642894021286606693236521) (5906073737803/10^11) (5906073737808/10^11) (by decide +kernel)
  push_cast at h
  exact h

theorem log_n7 :
    (778364059620/10^11 : ℝ) ≤ Real.log (2401) ∧ Real.log (2401) ≤ (778364059625/10^11 : ℝ) := by
  have h := enclose (2401) (778364059620/10^11) (778364059625/10^11) (by decide +kernel)
  push_cast at h
  exact h

theorem log_n11 :
    (959158109117/10^11 : ℝ) ≤ Real.log (14641) ∧ Real.log (14641) ≤ (959158109122/10^11 : ℝ) := by
  have h := enclose (14641) (959158109117/10^11) (959158109122/10^11) (by decide +kernel)
  push_cast at h
  exact h

theorem log_r7 :
    (-41657991/10^11 : ℝ) ≤ Real.log (2400/2401) ∧ Real.log (2400/2401) ≤ (-41657986/10^11 : ℝ) := by
  have h := enclose (2400/2401) (-41657991/10^11) (-41657986/10^11) (by decide +kernel)
  push_cast at h
  exact h

theorem log_r11 :
    (-6830370/10^11 : ℝ) ≤ Real.log (14640/14641) ∧ Real.log (14640/14641) ≤ (-6830365/10^11 : ℝ) := by
  have h := enclose (14640/14641) (-6830370/10^11) (-6830365/10^11) (by decide +kernel)
  push_cast at h
  exact h

theorem log_mass :
    (382492054480/10^11 : ℝ) ≤ Real.log (45829158858/10^9) ∧ Real.log (45829158858/10^9) ≤ (382492054485/10^11 : ℝ) := by
  have h := enclose (45829158858/10^9) (382492054480/10^11) (382492054485/10^11) (by decide +kernel)
  push_cast at h
  exact h

theorem log_overlap :
    (591064099505/10^11 : ℝ) ≤ Real.log (36894257/10^5) ∧ Real.log (36894257/10^5) ≤ (591064099510/10^11 : ℝ) := by
  have h := enclose (36894257/10^5) (591064099505/10^11) (591064099510/10^11) (by decide +kernel)
  push_cast at h
  exact h

theorem log_q :
    (16909912559/10^11 : ℝ) ≤ Real.log (12391743/10463900) ∧ Real.log (12391743/10463900) ≤ (16909912564/10^11 : ℝ) := by
  have h := enclose (12391743/10463900) (16909912559/10^11) (16909912564/10^11) (by decide +kernel)
  push_cast at h
  exact h

theorem log_scale :
    (961005564808/10^11 : ℝ) ≤ Real.log (14914) ∧ Real.log (14914) ≤ (961005564813/10^11 : ℝ) := by
  have h := enclose (14914) (961005564808/10^11) (961005564813/10^11) (by decide +kernel)
  push_cast at h
  exact h

theorem log_ratio :
    (-37630138228/10^11 : ℝ) ≤ Real.log (14914/21728) ∧ Real.log (14914/21728) ≤ (-37630138223/10^11 : ℝ) := by
  have h := enclose (14914/21728) (-37630138228/10^11) (-37630138223/10^11) (by decide +kernel)
  push_cast at h
  exact h

theorem log_scale8 :
    (207944154165/10^11 : ℝ) ≤ Real.log (8) ∧ Real.log (8) ≤ (207944154170/10^11 : ℝ) := by
  have h := enclose (8) (207944154165/10^11) (207944154170/10^11) (by decide +kernel)
  push_cast at h
  exact h

theorem log_limit :
    (1487676706006/10^11 : ℝ) ≤ Real.log (2890000) ∧ Real.log (2890000) ≤ (1487676706011/10^11 : ℝ) := by
  have h := enclose (2890000) (1487676706006/10^11) (1487676706011/10^11) (by decide +kernel)
  push_cast at h
  exact h

theorem log_split :
    (760090245952/10^11 : ℝ) ≤ Real.log (2000) ∧ Real.log (2000) ≤ (760090245957/10^11 : ℝ) := by
  have h := enclose (2000) (760090245952/10^11) (760090245957/10^11) (by decide +kernel)
  push_cast at h
  exact h

theorem log_small :
    (-2061928723/10^11 : ℝ) ≤ Real.log (48/49) ∧ Real.log (48/49) ≤ (-2061928718/10^11 : ℝ) := by
  have h := enclose (48/49) (-2061928723/10^11) (-2061928718/10^11) (by decide +kernel)
  push_cast at h
  exact h

theorem log_large :
    (-50012507/10^11 : ℝ) ≤ Real.log (1999/2000) ∧ Real.log (1999/2000) ≤ (-50012502/10^11 : ℝ) := by
  have h := enclose (1999/2000) (-50012507/10^11) (-50012502/10^11) (by decide +kernel)
  push_cast at h
  exact h

theorem log_five :
    (160943791241/10^11 : ℝ) ≤ Real.log (5) ∧ Real.log (5) ≤ (160943791246/10^11 : ℝ) := by
  have h := enclose (5) (160943791241/10^11) (160943791246/10^11) (by decide +kernel)
  push_cast at h
  exact h

theorem log_mf :
    (138629436109/10^11 : ℝ) ≤ Real.log (4) ∧ Real.log (4) ≤ (138629436114/10^11 : ℝ) := by
  have h := enclose (4) (138629436109/10^11) (138629436114/10^11) (by decide +kernel)
  push_cast at h
  exact h

theorem log_arch :
    (138879124129/10^11 : ℝ) ≤ Real.log (401/100) ∧ Real.log (401/100) ≤ (138879124134/10^11 : ℝ) := by
  have h := enclose (401/100) (138879124129/10^11) (138879124134/10^11) (by decide +kernel)
  push_cast at h
  exact h

theorem log_fourier :
    (-318356901106/10^11 : ℝ) ≤ Real.log (663/16000) ∧ Real.log (663/16000) ≤ (-318356901101/10^11 : ℝ) := by
  have h := enclose (663/16000) (-318356901106/10^11) (-318356901101/10^11) (by decide +kernel)
  push_cast at h
  exact h

theorem log_pi :
    (114472988584/10^11 : ℝ) ≤ Real.log Real.pi ∧ Real.log Real.pi ≤ (114472988586/10^11 : ℝ) := by
  have hlo : (314159265358979323846 / 10 ^ 20 : ℝ) < Real.pi := by
    have h := Real.pi_gt_d20
    norm_num at h ⊢
    linarith
  have hhi : Real.pi < (314159265358979323847 / 10 ^ 20 : ℝ) := by
    have h := Real.pi_lt_d20
    norm_num at h ⊢
    linarith
  have h1 := log_ge_of_le_logLo (y := 314159265358979323846 / 10 ^ 20)
    (lo := 114472988584/10^11) (by norm_num) (by decide +kernel)
  have h2 := log_le_of_logHi_le (y := 314159265358979323847 / 10 ^ 20)
    (hi := 114472988586/10^11) (by norm_num) (by decide +kernel)
  push_cast at h1 h2
  exact ⟨h1.trans (Real.log_le_log (by norm_num) hlo.le),
    (Real.log_le_log Real.pi_pos hhi.le).trans h2⟩

end UnitDistance.BinaryTower.Analytic
