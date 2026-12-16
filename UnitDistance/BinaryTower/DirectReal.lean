module

public import UnitDistance.BinaryTower.DirectQuadratic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.GCongr

@[expose] public section

/-! Sign certificates for the unique real root of H and its quadratic discriminant. -/
namespace UnitDistance.BinaryTower.Direct
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

theorem left (x : ℝ) (hx : x ≤ -1) : H x < 0 := by
  have h : 0 ≤ -x-1 := by linarith
  let y := -x-1
  have he : -H x = 1+5*y+17*y^2+34*y^3+50*y^4+54*y^5+42*y^6+22*y^7+7*y^8+y^9 := by
    unfold H y
    ring
  have hy : 0 ≤ y := h
  exact neg_pos.mp (by rw [he]; positivity)

theorem middle (x : ℝ) (hl : -1 ≤ x) (hr : x < 0) : H x < 0 := by
  have ha : 0 < -x := neg_pos.mpr hr
  have hb : 0 ≤ 1+x := by linarith
  have he : -H x = (-x)^7*((x+1)^2+1) + (x+1)^2 + 2*x^2*(1+x)*((1+x)+x^2) := by
    unfold H
    ring
  exact neg_pos.mp (by rw [he]; positivity)

theorem right (x : ℝ) (hl : 0 ≤ x) (hr : x ≤ 5/4) : H x < 0 := by
  have hb : 0 ≤ 5-4*x := by linarith
  have he : -65536*H x = (5-4*x)*(16384*x^8+53248*x^7+99328*x^6+124160*x^5+
      122432*x^4+87504*x^3+43844*x^2+5653*x) + 102807*x + 65536 := by
    unfold H
    ring
  have hp : 0 < -65536*H x := by rw [he]; positivity
  linarith

theorem root_left {x : ℝ} (h : H x = 0) : 5/4 < x := by
  by_contra! hx
  rcases le_or_gt x (-1) with ha|ha
  · exact (left _ ha).ne h
  rcases lt_or_ge x 0 with hb|hb
  · exact (middle _ ha.le hb).ne h
  exact (right _ hb hx).ne h

theorem move (x : ℝ) :
    262144*H x = -776179+26064932*(x-5/4)+109811008*(x-5/4)^2+
      203916544*(x-5/4)^3+221914624*(x-5/4)^4+154662912*(x-5/4)^5+
      70533120*(x-5/4)^6+20512768*(x-5/4)^7+3473408*(x-5/4)^8+262144*(x-5/4)^9 := by
  unfold H
  ring

theorem strict {x y : ℝ} (hx : 5/4 ≤ x) (h : x < y) : H x < H y := by
  have ha : 0 ≤ x-5/4 := sub_nonneg.mpr hx
  have hb : 0 ≤ y-5/4 := sub_nonneg.mpr (hx.trans h.le)
  apply lt_of_mul_lt_mul_left _ (by norm_num : (0:ℝ) ≤ 262144)
  rw [move,move]
  gcongr

theorem unique {x y : ℝ} (hx : H x = 0) (hy : H y = 0) : x = y := by
  rcases lt_trichotomy x y with h|h|h
  · exact absurd (hx.trans hy.symm) (strict (root_left hx).le h).ne
  · exact h
  · exact absurd (hy.trans hx.symm) (strict (root_left hy).le h).ne

theorem root_right {x : ℝ} (hx : H x = 0) : x < 383/300 := by
  have hp : 0 < H (383/300 : ℝ) := by norm_num [H]
  by_contra! he
  rcases he.eq_or_lt with h|h
  · rw [h,hx] at hp
    exact hp.false
  exact (hp.trans (strict (by norm_num) h)).ne hx.symm

theorem shift_delta (x : ℝ) : delta.ev x =
    -3+4*(x-1)+20*(x-1)^2+16*(x-1)^3+4*(x-1)^4 := by
  simp [delta,V.ev]
  ring

theorem delta_neg {x : ℝ} (hx : H x = 0) : delta.ev x < 0 := by
  have ha : 0 ≤ x-1 := by linarith [root_left hx]
  have hb := root_right hx
  have he : delta.ev x ≤ delta.ev (383/300:ℝ) := by
    rw [shift_delta,shift_delta]
    gcongr
    all_goals linarith
  exact he.trans_lt (by norm_num [delta,V.ev])

end UnitDistance.BinaryTower.Direct
