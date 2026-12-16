module

public import UnitDistance.MixedTower.Local.Artin
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# The four elementary letters at the dyadic base

The first, third and fourth principal-unit grades are represented by
`1+π`, `1+π³` and `5`. Squaring the first letter covers the missing
second grade. The remaining units are squares by lifting a root of
`Y² + Y = (u-1)/4`.
-/

noncomputable section

namespace UnitDistance.MixedTower.Local

open scoped ValuativeRel
open LocalFieldTheory
open Polynomial

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CharZero K]
  {π : K} (D : Dyadic K π)

namespace Dyadic

local notation "B" => localCompleteDVF K
local notation "ν" => ValuationTheory.DiscreteValuationField.CompleteDVF.valuation (localCompleteDVF K)

include D
section
omit [CharZero K]

theorem grade_step {x : K} {n : ℕ} (h : ν x < ν π ^ n) : ν x ≤ ν π ^ (n+1) := by
  let a := x / π^n
  have ha : ν a < 1 := by
    rw [show a = x / π^n from rfl, map_div₀, map_pow]
    exact (div_lt_one₀ (pow_pos D.uniformizer.val_pos _)).mpr h
  let a' : (B).valuationSubring := ⟨a,ha.le⟩
  let π' : (B).valuationSubring := ⟨π,D.uniformizer.val_lt_one.le⟩
  have hm : a' ∈ (B).maximalIdeal := ((B).mem_maximalIdeal_iff _).mpr ha
  have hu : (ν).IsUniformizer (π' : K) := D.uniformizer
  rw [(B).maximalIdeal_eq_span_uniformizer hu, Ideal.mem_span_singleton] at hm
  have hh : ν a ≤ ν π := (Valuation.valuationSubring.integers (v := ν)).le_of_dvd hm
  unfold a at hh
  rw [map_div₀, map_pow, div_le_iff₀ (pow_pos D.uniformizer.val_pos _), ← pow_succ'] at hh
  exact hh

theorem unit_residue {x : K} (h : ν x = 1) : ν (x-1) < 1 := by
  let a : (B).valuationSubring := ⟨x,h.le⟩
  let k := (B).residueField
  let : Finite k := Nat.finite_of_card_ne_zero (D.card.trans_ne (by decide))
  let : Fintype k := Fintype.ofFinite k
  have hc : Fintype.card k = 2 := by rw [← Nat.card_eq_fintype_card]; exact D.card
  have hn : (B).residueMap a ≠ 0 := by
    rw [ne_eq, (B).residue_eq_zero_iff, (B).mem_maximalIdeal_iff]
    exact h.not_lt
  have he := FiniteField.pow_card ((B).residueMap a)
  rw [hc, pow_two] at he
  have hr : (B).residueMap a = 1 := mul_left_cancel₀ hn (by rwa [mul_one])
  have hz : a-1 ∈ (B).maximalIdeal := by
    rw [← (B).residue_eq_zero_iff, map_sub, hr, map_one, sub_self]
  exact ((B).mem_maximalIdeal_iff _).mp hz

theorem equal_grade {x y : K} (h : ν x = ν y) (hy : 0 < ν y) : ν (x-y) < ν y := by
  have hh : ν (x/y) = 1 := by rw [map_div₀, h, div_self hy.ne']
  have hl := D.unit_residue hh
  have hn : y ≠ 0 := fun he => hy.ne' (by rw [he,map_zero])
  rw [div_sub_one hn, map_div₀, div_lt_one₀ hy] at hl
  exact hl

theorem four_val : ν 4 = ν π ^ 4 := by
  rw [show (4:K) = 2^2 by norm_num, map_pow, D.two, ← pow_mul]

end

theorem deep_square (u : Kˣ) (h : ν ((u:K)-1) < ν π ^ 4) : ∃ a : Kˣ, a^2 = u := by
  let z := ((u:K)-1)/4
  have h4 : (4:K) ≠ 0 := by norm_num
  have hz : ν z < 1 := by
    unfold z
    rw [map_div₀, D.four_val]
    exact (div_lt_one₀ (pow_pos D.uniformizer.val_pos _)).mpr h
  let c : (B).valuationSubring := ⟨z,hz.le⟩
  let f := (X^2 + X - C c : (B).valuationSubring[X])
  have hm : f.Monic := by
    apply Monic.sub_of_left
    · apply Monic.add_of_left (monic_X_pow _)
      simp
    · exact lt_of_le_of_lt degree_C_le
        (by rw [degree_add_eq_left_of_degree_lt (by simp)]; simp)
  have hr : f.eval 0 ∈ (B).maximalIdeal := by
    have hc : c ∈ (B).maximalIdeal := ((B).mem_maximalIdeal_iff _).mpr hz
    simpa [f] using hc
  have hs : IsUnit (Ideal.Quotient.mk (B).maximalIdeal (f.derivative.eval 0)) := by simp [f]
  let : HenselianRing (B).valuationSubring (B).maximalIdeal := (B).henselianRing
  obtain ⟨a,ha,_⟩ := HenselianRing.is_henselian f hm 0 hr hs
  have he : a^2+a = c := by simpa [f, IsRoot.def, sub_eq_zero] using ha
  have he' : (a:K)^2+a = z := congrArg Subtype.val he
  unfold z at he'
  rw [eq_div_iff h4] at he'
  have hh : (1+2*(a:K))^2 = (u:K) := by linear_combination he'
  have hn : 1+2*(a:K) ≠ 0 := by
    intro h0
    exact u.ne_zero (by rw [← hh, h0]; simp)
  exact ⟨Units.mk0 _ hn, Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hh)⟩

omit [CharZero K] in
theorem kill_grade {G : Type*} [Group G] (χ : Kˣ →* G) {n : ℕ}
    (g : Kˣ) (hg : χ g = 1) (hval : ν ((g:K)-1) = ν π ^ n) (hn : 0 < n)
    (hl : ∀ u : Kˣ, ν ((u:K)-1) < ν π ^ n → χ u = 1) :
    ∀ u : Kˣ, ν ((u:K)-1) ≤ ν π ^ n → χ u = 1 := by
  intro u hu
  rcases hu.eq_or_lt with hu|hu
  · have hv : ν (g:K) = 1 := by
      have h : ν ((g:K)-1) < ν 1 := by
        rw [map_one, hval]
        exact pow_lt_one₀ zero_le D.uniformizer.val_lt_one hn.ne'
      rw [(ν).map_eq_of_sub_lt h, map_one]
    have hle := D.equal_grade (hu.trans hval.symm) (hval.symm ▸ pow_pos D.uniformizer.val_pos n)
    rw [sub_sub_sub_cancel_right, hval] at hle
    have hc : ν (↑(u / g) - (1:K)) < ν π ^ n := by
      rw [Units.val_div_eq_div_val, div_sub_one g.ne_zero, map_div₀, hv, div_one]
      exact hle
    have hh := hl (u / g) hc
    rwa [_root_.map_div, hg, div_one] at hh
  · exact hl u hu

theorem ua_sq_val : ν ((↑(D.ua^2) : K) - 1) = ν π ^ 2 := by
  rw [Units.val_pow_eq_pow_val, coe_ua, show (1+π)^2-1 = 2*π + π^2 by ring]
  have hl : ν (2*π) < ν (π^2) := by
    rw [map_mul, map_pow, D.two]
    exact mul_lt_of_lt_one_right (pow_pos D.uniformizer.val_pos _) D.uniformizer.val_lt_one
  rw [(ν).map_add_eq_of_lt_right hl, map_pow]

theorem kill_units {G : Type*} [Group G] (χ : Kˣ →* G) (hsq : ∀ g : G, g^2 = 1)
    (ha : χ D.ua = 1) (hb : χ D.ub = 1) (hc : χ D.uc = 1)
    (u : Kˣ) (hu : ν (u:K) = 1) : χ u = 1 := by
  have h₅ : ∀ w : Kˣ, ν ((w:K)-1) < ν π ^ 4 → χ w = 1 := by
    intro w hw
    obtain ⟨a,rfl⟩ := D.deep_square w hw
    rw [map_pow, hsq]
  have h₄ := D.kill_grade χ D.uc hc (by rw [coe_uc, show (5:K)-1=4 by norm_num, D.four_val])
    (by decide) h₅
  have h₃ := D.kill_grade χ D.ub hb (n := 3) (by rw [coe_ub, add_sub_cancel_left, map_pow])
    (by decide) (fun w hw => h₄ w (D.grade_step hw))
  have h₂ := D.kill_grade χ (D.ua^2) (by rw [map_pow,hsq]) D.ua_sq_val
    (by decide) (fun w hw => h₃ w (D.grade_step hw))
  have h₁ := D.kill_grade χ D.ua ha (n := 1) (by rw [coe_ua, add_sub_cancel_left, pow_one])
    (by decide) (fun w hw => h₂ w (D.grade_step hw))
  exact h₁ u (D.grade_step (n := 0) (by rw [pow_zero]; exact D.unit_residue hu))

theorem kill_all {G : Type*} [Group G] (χ : Kˣ →* G) (hsq : ∀ g : G, g^2 = 1)
    (ha : χ D.ua = 1) (hb : χ D.ub = 1) (hc : χ D.uc = 1) (hf : χ D.uf = 1)
    (u : Kˣ) : χ u = 1 := by
  let z := Units.map (ν).toMonoidHom u
  have hz : z ∈ (ν).valueGroup := by
    apply MonoidWithZeroHom.mem_valueGroup
    exact ⟨(u:K),rfl⟩
  rw [D.uniformizer.zpowers_eq_valueGroup, Subgroup.mem_zpowers_iff] at hz
  obtain ⟨n,hn⟩ := hz
  have he : ν (↑(D.uf^n) : K) = ν (u:K) := by
    change ↑(Units.map (ν).toMonoidHom (D.uf^n)) = (z : (B).ValueGroup)
    rw [map_zpow]
    have hf' : Units.map (ν).toMonoidHom D.uf = Units.mk0 (ν π) D.uniformizer.val_ne_zero := Units.ext rfl
    rw [hf',hn]
  have hv : ν (↑(u / D.uf^n) : K) = 1 := by
    rw [Units.val_div_eq_div_val, map_div₀, he, div_self (by simp)]
  have hh := D.kill_units χ hsq ha hb hc (u / D.uf^n) hv
  rwa [_root_.map_div, map_zpow, hf, one_zpow, div_one] at hh

end Dyadic

end UnitDistance.MixedTower.Local

