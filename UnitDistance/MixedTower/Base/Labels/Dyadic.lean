module

public import UnitDistance.MixedTower.Base.Labels.Quadratic

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-!
# The dyadic Hilbert pairing

In the ordered basis 1+π, 1+π³, 5, π the Hilbert matrix exchanges
the first two and the last two coordinates. The missing nonzero entries
follow from nondegeneracy after eliminating the others by explicit norms.
-/

noncomputable section
namespace UnitDistance.MixedTower.Base.Labels
open scoped ValuativeRel
open LocalFieldTheory UnitDistance.MixedTower.Local
open UnitDistance.Sqrt241.Relation UnitDistance.Multiquadratic

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CharZero K]
  {π : K} (D : Dyadic K π)

local notation "ν" => ValuationTheory.DiscreteValuationField.CompleteDVF.valuation (localCompleteDVF K)
local notation "G" => Gal(AlgebraicClosure K/K)

include D
omit [CharZero K] in
theorem square_depth (x : K) (hx : ν x = 1) :
    ν (x^2 - 1) = ν π ^ 2 ∨ ν (x^2 - 1) < ν π ^ 4 := by
  have hm : ν (x-1) ≤ ν π := by simpa using D.grade_step (n := 0) (by simpa using D.unit_residue hx)
  have hp := D.uniformizer.val_pos
  have hlt := D.uniformizer.val_lt_one
  have h2 : ν 2 < ν π := by rw [D.two,sq]; exact mul_lt_of_lt_one_right hp hlt
  rw [show x^2 - 1 = (x - 1) * (x + 1) by ring,map_mul]
  rcases hm.eq_or_lt with h|h
  · left
    have he : ν (x+1) = ν (x-1) := by
      rw [show x+1 = (x-1) + 2 by ring]
      exact (ν).map_add_eq_of_lt_left (h.symm ▸ h2)
    rw [he,h,sq]
  · right
    have hl : ν (x-1) ≤ ν 2 := by
      rw [D.two]
      exact D.grade_step (n:=1) (by simpa using h)
    have hr : ν (x+1) ≤ ν 2 := by
      rw [show x+1 = (x-1) + 2 by ring]
      exact ((ν).map_add _ _).trans (max_le hl le_rfl)
    rw [show ν π ^ 4 = ν 2 * ν 2 by rw [D.two,← pow_add]]
    have h2p : 0 < ν 2 := by rw [D.two]; exact pow_pos hp _
    rcases hl.eq_or_lt with e|e
    · have he : ν (x+1) < ν 2 := by
        apply hr.lt_of_ne
        intro hh
        have hz := D.equal_grade (x:=x+1) (y:=x-1) (hh.trans e.symm)
          (by rw [e]; exact h2p)
        rw [show x+1-(x-1)=2 by ring,e] at hz
        exact lt_irrefl _ hz
      rw [e]
      exact mul_lt_mul_of_pos_left he h2p
    · exact (mul_le_mul_of_nonneg_left hr zero_le).trans_lt (mul_lt_mul_of_pos_right e h2p)

omit [CharZero K] in
theorem unit_nonsquare {u : K} {n : ℕ}
    (hu : ν (u - 1) = ν π ^ n) (hn : n = 1 ∨ n = 3 ∨ n = 4) : ¬ IsSquare u := by
  rintro ⟨x,hx⟩
  have hp := D.uniformizer.val_pos
  have hl := D.uniformizer.val_lt_one
  have hv : ν u = 1 := by
    have h : ν (u - 1) < 1 := by rw [hu]; exact pow_lt_one₀ zero_le hl (by omega)
    simpa [add_comm] using (ν).map_one_add_of_lt h
  rw [hx,← sq,map_pow] at hv
  have hx1 : ν x = 1 := by
    rcases lt_trichotomy (ν x) 1 with e|e|e
    · exact False.elim ((pow_lt_one₀ zero_le e (by decide : 2 ≠ 0)).ne hv)
    · exact e
    · exact False.elim ((one_lt_pow₀ e (by decide : 2 ≠ 0)).ne hv.symm)
  have hh := square_depth D x hx1
  rw [hx,← sq] at hu
  rw [hu] at hh
  have h1 := pow_right_strictAnti₀ hp hl
  exact hh.elim (fun h => (show n ≠ 2 by omega) (h1.injective h))
    (fun h => (show ¬ 4 < n by omega) (h1.lt_iff_gt.mp h))

omit [CharZero K] in
theorem nonsquare_f : ¬ IsSquare (D.uf : K) := by
  rintro ⟨x,hx⟩
  change π = x*x at hx
  have he : ν π = ν x * ν x := by rw [hx,map_mul]
  have hl : ν x < 1 := by
    by_contra! h
    exact D.uniformizer.val_lt_one.not_ge (he.symm ▸ one_le_mul_of_one_le_of_one_le h h)
  have hle : ν x ≤ ν π := by simpa using D.grade_step (n:=0) (by simpa using hl)
  have hp : 0 < ν x := by
    have h := D.uniformizer.val_pos
    rw [he] at h
    exact pos_of_mul_pos_left h zero_le
  exact hle.not_gt (he.symm ▸ mul_lt_of_lt_one_right hp hl)

theorem nonsquare_a : ¬ IsSquare (D.ua : K) :=
  unit_nonsquare D (n:=1) (by simp) (by decide)

theorem nonsquare_b : ¬ IsSquare (D.ub : K) :=
  unit_nonsquare D (n:=3) (by simp) (by decide)

theorem nonsquare_c : ¬ IsSquare (D.uc : K) :=
  unit_nonsquare D (n:=4) (by rw [Dyadic.coe_uc,show (5:K)-1=4 by norm_num,D.four_val]) (by decide)

theorem five_aux {u : K} (hu : ν u = 1) : ∃ x : K, x^2 = 5 + 4*u := by
  let z := 5+4*u
  have h : ν (z-1) < ν π ^ 4 := by
    rw [show z - 1 = 4*(u+1) by unfold z; ring,map_mul,D.four_val]
    apply mul_lt_of_lt_one_right (pow_pos D.uniformizer.val_pos _)
    simpa only [show -u - 1 = -(u+1) by ring,Valuation.map_neg] using D.unit_residue (x:= -u) (by rw [Valuation.map_neg,hu])
  have hz : z ≠ 0 := by
    intro he
    rw [he,zero_sub,Valuation.map_neg,map_one] at h
    exact (pow_lt_one₀ zero_le D.uniformizer.val_lt_one (by decide : 4 ≠ 0)).asymm h
  obtain ⟨x,hx⟩ := D.deep_square (Units.mk0 z hz) h
  exact ⟨x, by rw [← Units.val_pow_eq_pow_val,hx]; rfl⟩

theorem reads_five {σ : G} {u : Kˣ} (hu : ν (u : K) = 1) (hσ : HasArtin K σ u) :
    Reads σ (D.uc : K) 0 := by
  obtain ⟨x,hx⟩ := five_aux D hu
  exact reads_norm hσ (x/2) (1/2) (by rw [Dyadic.coe_uc]; linear_combination hx/4)

theorem reads_c {σ : G} {u : K} (hu : ν u = 1) (hσ : HasArtin K σ D.uc) :
    Reads σ u 0 := by
  obtain ⟨x,hx⟩ := five_aux D hu
  exact reads_norm hσ x 2 (by rw [Dyadic.coe_uc]; linear_combination hx)

theorem a_val : ν (D.ua : K) = 1 := (ν).map_one_add_of_lt D.uniformizer.val_lt_one

theorem b_val : ν (D.ub : K) = 1 := by
  apply (ν).map_one_add_of_lt
  rw [map_pow]
  exact pow_lt_one₀ zero_le D.uniformizer.val_lt_one (by decide)

theorem c_val : ν (D.uc : K) = 1 := by
  rw [Dyadic.coe_uc,show (5:K) = 1+4 by norm_num]
  apply (ν).map_one_add_of_lt
  rw [D.four_val]
  exact pow_lt_one₀ zero_le D.uniformizer.val_lt_one (by decide)

end UnitDistance.MixedTower.Base.Labels
