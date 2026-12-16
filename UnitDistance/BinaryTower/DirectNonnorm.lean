module

public import UnitDistance.MixedTower.Relations.Odd
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

/-! A uniform nonnorm for an arbitrary prime, including the two dyads.
Take a global lift c for which T² + T + c has no residue root.
The value of this polynomial is always a nonzero square in the value
group. Completing the square gives a nonnorm from K(√π). -/

noncomputable section
open WithZero NumberField IsDedekindDomain
open scoped NumberField
open UnitDistance.MixedTower.Relations

namespace UnitDistance.BinaryTower.DirectRelations

theorem missing (k : Type*) [Field k] [Finite k] :
    ∃ c : k, ∀ x : k, x^2+x+c ≠ 0 := by
  let f : k → k := fun x => -(x^2+x)
  have h : ¬ Function.Surjective f := by
    intro hs
    have e := (Finite.injective_iff_surjective.mpr hs)
      (show f 0 = f (-1) by simp [f])
    exact neg_ne_zero.mpr one_ne_zero e.symm
  unfold Function.Surjective at h
  push Not at h
  obtain ⟨c,hc⟩ := h
  refine ⟨c,fun x he => hc x ?_⟩
  unfold f
  linear_combination -he

variable {A : Type*} [Field A] (v : Valuation A ℤᵐ⁰)

theorem exact_value (c : v.integer)
    (hc : ∀ t : IsLocalRing.ResidueField v.integer, t^2+t+IsLocalRing.residue _ c ≠ 0)
    (x : A) : v (x^2+x+(c:A)) = (max (v x) 1)^2 := by
  by_cases hx : v x ≤ 1
  · let z : v.integer := ⟨x,hx⟩
    have hu : IsUnit (z^2+z+c) := by
      by_contra h
      have he : IsLocalRing.residue v.integer (z^2+z+c) = 0 := by
        rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        exact h
      rw [map_add,map_add,map_pow] at he
      exact hc _ he
    have h1 : v ((z^2+z+c : v.integer) : A) = 1 :=
      (Valuation.integer.integers v).isUnit_iff_valuation_eq_one.mp hu
    rw [max_eq_right hx,one_pow]
    simpa [z] using h1
  · have hv := lt_of_not_ge hx
    have hp := zero_lt_one.trans hv
    have hl : v x < v (x^2) := by
      rw [map_pow,sq]
      exact lt_mul_of_one_lt_right hp hv
    have hc' : v (c : A) ≤ 1 := c.property
    rw [max_eq_left hv.le,v.map_add_eq_of_lt_left (show v (c:A) < v (x^2+x) by
        rw [v.map_add_eq_of_lt_left hl]
        exact (hc'.trans_lt hv).trans hl),v.map_add_eq_of_lt_left hl,map_pow]

theorem nonsplit [CharZero A] {π : A} (hπ : v π = exp (-1 : ℤ)) (c : v.integer)
    (hc : ∀ t : IsLocalRing.ResidueField v.integer, t^2+t+IsLocalRing.residue _ c ≠ 0)
    (x y : A) : x^2 - π*y^2 ≠ 1-4*(c:A) := by
  intro h
  let X := (x-1)/2
  have he : X^2+X+(c:A) = π*(y/2)^2 := by
    unfold X
    linear_combination h/4
  have hv := exact_value v c hc X
  have hb : max (v X) 1 ≠ 0 := (zero_lt_one.trans_le (le_max_right _ _)).ne'
  rw [he,map_mul,map_pow,hπ] at hv
  exact odd hb hv.symm

open UnitDistance.Local.AdicResidue

theorem global_non_norm (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    {π : K} (hπ : v.valuation K π = exp (-1 : ℤ)) :
    ∃ b : Kˣ, ∀ x y : v.adicCompletion K,
      x^2 - algebraMap K (v.adicCompletion K) π*y^2 ≠
        algebraMap K (v.adicCompletion K) (b : K) := by
  let L := v.adicCompletion K
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let ν := (Valued.v : Valuation L ℤᵐ⁰)
  let e := completionResidueEquiv (𝓞 K) K v
  obtain ⟨t,ht⟩ := missing (Valued.ResidueField (v.adicCompletion K))
  obtain ⟨a,ha⟩ := residueMap_surjective (𝓞 K) K v (e.symm t)
  have he := (congrArg e ha).trans (e.apply_symm_apply t)
  let c : ν.integer := ⟨algebraMap K L (a : K),
    (v.valuedAdicCompletion_eq_valuation' _).le.trans (v.valuation_le_one a)⟩
  have hr : IsLocalRing.residue ν.integer c = t := he
  have hq : ν (algebraMap K L π) = exp (-1 : ℤ) :=
    (v.valuedAdicCompletion_eq_valuation' π).trans hπ
  let b : K := 1-4*(a:K)
  have hm : algebraMap K L b = 1-4*(c:L) := by
    unfold b
    rw [map_sub,map_mul,map_one,map_ofNat]
  have hn (x y : L) : x^2 - algebraMap K L π*y^2 ≠ algebraMap K L b := by
    rw [hm]
    exact nonsplit ν hq c (by rw [hr]; exact ht) x y
  have hb : b ≠ 0 := by
    intro h
    exact hn 0 0 (by rw [h]; simp)
  exact ⟨Units.mk0 b hb,hn⟩

end UnitDistance.BinaryTower.DirectRelations
