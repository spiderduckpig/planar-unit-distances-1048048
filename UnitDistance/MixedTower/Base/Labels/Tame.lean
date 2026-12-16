module

public import UnitDistance.MixedTower.Base.Labels.Norm

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-!
# Tame Hilbert symbols for a nonsquare unit and a uniformizer
-/

noncomputable section
namespace UnitDistance.MixedTower.Base.Labels
open scoped ValuativeRel
open LocalFieldTheory UnitDistance.MixedTower.Local
open WithZero

variable {K : Type} [Field K] (v : Valuation K ℤᵐ⁰) {u π : Kˣ}

def ResidueNonsquare (u : K) := ∀ x : K, v x ≤ 1 → v (x^2 - u) = 1

variable {v} in
theorem ResidueNonsquare.unit {a : K} (h : ResidueNonsquare v a) : v a = 1 := by
  simpa using h 0 (by simp)

variable {v} in
theorem ResidueNonsquare.nonsquare {a : K} (h : ResidueNonsquare v a) : ¬ IsSquare a := by
  rintro ⟨b,hb⟩
  have hv := h.unit
  rw [hb,← sq,map_pow] at hv
  have hb' : v b ≤ 1 := le_of_not_gt fun he =>
    (one_lt_pow₀ he (by decide : 2 ≠ 0)).ne hv.symm
  have hx := h b hb'
  rw [hb,sq,sub_self,map_zero] at hx
  exact zero_ne_one hx

theorem no_norm_tame (hπ : v (π:K) = exp (-1 : ℤ)) (hu : ResidueNonsquare v (u:K))
    (x y : K) : x^2 - (π:K) * y^2 ≠ (u:K) := by
  intro he
  have eq : v (x^2 - (u:K)) = exp (-1 : ℤ) * v y ^ 2 := by
    rw [show x^2 - (u:K) = (π:K) * y^2 by rw [← he]; ring,map_mul,map_pow,hπ]
  by_cases hx : v x ≤ 1
  · apply Relations.odd (a := 1) (b := v y) one_ne_zero
    rw [one_pow,← hu x hx,eq]
  · have hl : v (u:K) < v (x^2) := by
      rw [hu.unit,map_pow]
      exact one_lt_pow₀ (lt_of_not_ge hx) (by decide)
    rw [v.map_sub_eq_of_lt_left hl,map_pow] at eq
    exact Relations.odd ((zero_lt_one.trans (lt_of_not_ge hx)).ne') eq

theorem no_norm_tame' (hπ : v (π:K) = exp (-1 : ℤ)) (hu : ResidueNonsquare v (u:K))
    (x y : K) : x^2 - (u:K) * y^2 ≠ (π:K) := by
  intro he
  by_cases hy : y = 0
  · apply Relations.pi_nonsquare v hπ
    exact ⟨x,by rw [← he,hy]; ring⟩
  · apply no_norm_tame v hπ hu (x/y) (1/y)
    rw [← he]
    field_simp
    ring

variable [CharZero K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
local notation "G" => Gal(AlgebraicClosure K/K)

theorem tame_reads (hπ : v (π:K) = exp (-1 : ℤ)) (hu : ResidueNonsquare v (u:K))
    (i : K) (hi : i^2 = -1) {s t : G} (hs : HasArtin K s u) (ht : HasArtin K t π)
    (e : Fin 2 → ZMod 2) (j : Fin 2) :
    Reads (![s,t] j) (tmClass (u:K) (π:K) e) (e j) := by
  fin_cases j
  · have h := reads_not_norm hs (Relations.pi_nonsquare v hπ) (no_norm_tame v hπ hu)
    simpa [tmClass] using reads_mul (h.bit (e 0)) ((reads_same hs i hi).bit (e 1))
  · have h := reads_not_norm ht hu.nonsquare (no_norm_tame' v hπ hu)
    simpa [tmClass] using reads_mul ((reads_same ht i hi).bit (e 0)) (h.bit (e 1))

end UnitDistance.MixedTower.Base.Labels
