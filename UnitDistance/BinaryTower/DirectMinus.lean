module

public import UnitDistance.BinaryTower.DirectNonnorm

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

/-! Obstruct the norm −1 for u with odd power 1 + 2a. The proof works
even if the proposed solution has denominators. The second case is
essential when the quotient is taken over the full local field. -/

noncomputable section
open WithZero NumberField IsDedekindDomain
open scoped NumberField
open UnitDistance.MixedTower.Relations

namespace UnitDistance.BinaryTower.DirectRelations

variable {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰)

theorem digit_polynomial (a : v.integer)
    (ha : ∀ t : IsLocalRing.ResidueField v.integer, t^2+t-IsLocalRing.residue _ a ≠ 0)
    (b : K) : v ((a:K)*b^2+b-1) = (max (v b) 1)^2 := by
  have h (x : K) : v (x^2+x-(a:K)) = (max (v x) 1)^2 := by
    have hc : ∀ t : IsLocalRing.ResidueField v.integer,
        t^2+t+IsLocalRing.residue _ (-a) ≠ 0 := by
      intro t
      rw [map_neg,← sub_eq_add_neg]
      exact ha t
    rw [sub_eq_add_neg]
    exact exact_value v (-a) hc x
  have hv : v (a:K) = 1 := by simpa using h 0
  have he := h ((a:K)*b)
  rw [show ((a:K)*b)^2+(a:K)*b-(a:K) = (a:K)*((a:K)*b^2+b-1) by ring,
    map_mul,map_mul,hv,one_mul,one_mul] at he
  exact he

theorem not_minus (h2 : v 2 = exp (-1 : ℤ))
    (a : v.integer)
    (ha : ∀ t : IsLocalRing.ResidueField v.integer, t^2+t-IsLocalRing.residue _ a ≠ 0)
    (x b : K) : x^2-(1+2*(a:K))*b^2 ≠ -1 := by
  intro he
  let z := x+1-b
  let m := max (v b) 1
  let q : K := (a:K)*b^2+b-1
  have hq : v q = m^2 := digit_polynomial v a ha b
  have hm : 0 < m := zero_lt_one.trans_le (le_max_right _ _)
  have hlt : v 2 < 1 := by rw [h2,exp_lt_one_iff]; decide
  have hb : v (1-b) ≤ m := v.map_sub_le (by rw [map_one]; exact le_max_right _ _)
    (le_max_left _ _)
  have hz : z^2 = 2*(q+z*(1-b)) := by
    unfold z q
    linear_combination he
  have hv := congrArg v hz
  rw [map_pow,map_mul] at hv
  rcases lt_or_ge (v z) m with hh|hh
  · have ht : v (z*(1-b)) < v q := by
      rw [map_mul,hq,sq]
      exact (mul_le_mul_of_nonneg_left hb zero_le).trans_lt
        (mul_lt_mul_of_pos_right hh hm)
    rw [v.map_add_eq_of_lt_left ht,hq,h2] at hv
    have hn : v z ≠ 0 := by
      intro h
      have hk : exp (-1 : ℤ) * m^2 ≠ 0 := mul_ne_zero (by simp) (pow_ne_zero _ hm.ne')
      exact hk (hv.symm.trans (by simp [h]))
    exact odd hn hv
  · have hp := hm.trans_le hh
    have hu : v (q+z*(1-b)) ≤ v z ^ 2 := by
      apply v.map_add_le
      · rw [hq,sq,sq]
        exact mul_le_mul hh hh zero_le zero_le
      rw [map_mul,sq]
      exact mul_le_mul_of_nonneg_left (hb.trans hh) zero_le
    have hl := mul_lt_mul_of_pos_right hlt (pow_pos hp 2)
    rw [one_mul] at hl
    exact hl.not_ge (hv.le.trans (mul_le_mul_of_nonneg_left hu zero_le))

theorem not_minus_odd (h2 : v 2 = exp (-1 : ℤ)) {u : K} (hu : u ≠ 0)
    (a : v.integer) {n : ℕ} (hn : Odd n) (he : u^n = 1+2*(a:K))
    (ha : ∀ t : IsLocalRing.ResidueField v.integer, t^2+t-IsLocalRing.residue _ a ≠ 0)
    (x y : K) : x^2-u*y^2 ≠ -1 := by
  obtain ⟨s,rfl⟩ := hn
  intro h
  apply not_minus v h2 a ha x (y/u^s)
  rw [← he,Nat.mul_comm 2 s,pow_succ u (s*2),pow_mul u s 2,div_pow]
  rw [show (u^s)^2*u*(y^2/(u^s)^2) = u*y^2 by field_simp]
  exact h

end UnitDistance.BinaryTower.DirectRelations
