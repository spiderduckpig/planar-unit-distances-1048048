-- Specialized from UnitDistance.MixedTower.Overlap.DigammaWindow (see lean/NOTICE).
module

public import UnitDistance.BinaryTower.ProfileDirect.Overlap.Digamma

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

namespace UnitDistance.BinaryTower.ProfileDirect.Witness.Digamma

def shifts {R : Type*} [Field R] (d : R) : ℕ → R
  | 0 => 0
  | n+1 => shifts d n + 1 / (1+d+n)

theorem center_nat {d : ℝ} (h : 0 ≤ d) (n : ℕ) :
    center (1+d+n) = center (1+d) + shifts d n := by
  induction n with
  | zero => simp [shifts]
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc,center_succ (by positivity : 0 < 1+d+n),ih,shifts,add_assoc]

theorem cast_shifts (d : ℚ) (n : ℕ) :
    ((shifts d n : ℚ) : ℝ) = shifts (d : ℝ) n := by
  induction n with
  | zero => simp [shifts]
  | succ n ih => simp [shifts,ih]

theorem cast_term (d x : ℚ) (n : ℕ) :
    ((term d x n : ℚ) : ℝ) = term (d : ℝ) (x : ℝ) n := by
  induction n with
  | zero => simp [term]
  | succ n ih => simp [term,ih]

theorem cast_series (d x : ℚ) (n : ℕ) :
    ((series d x n : ℚ) : ℝ) = series (d : ℝ) (x : ℝ) n := by
  induction n with
  | zero => simp [series]
  | succ n ih => simp [series,ih,cast_term]

def approx (d : ℚ) (m n k : ℕ) : ℚ :=
  shifts 0 n - shifts d n + shifts d m + series d (1+n) k

theorem enclosure (d : ℚ) (hd : 0 ≤ d) (hd1 : d ≤ 1) (m n k : ℕ)
    (hn : 0 < n) (hk : 0 < k) :
    (approx d m n k : ℝ) ≤ center ((1+d+m : ℚ) : ℝ) ∧
    center ((1+d+m : ℚ) : ℝ) ≤ ((approx d m n k + term d (1+n) k : ℚ) : ℝ) := by
  have hd' : 0 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd1' : (d:ℝ) ≤ 1 := by exact_mod_cast hd1
  have hx : 2 ≤ (1+n : ℝ) := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hb := bounds hd' hd1' k hk hx
  have hzero := center_nat (d := 0) le_rfl n
  rw [add_zero,center_one,zero_add] at hzero
  unfold diff at hb
  rw [show 1+(n:ℝ)+(d:ℝ) = 1+d+n by ring,center_nat hd',hzero] at hb
  unfold approx
  push_cast
  simp only [cast_shifts,cast_series,cast_term]
  push_cast
  rw [center_nat hd']
  constructor <;> linarith

end UnitDistance.BinaryTower.ProfileDirect.Witness.Digamma
