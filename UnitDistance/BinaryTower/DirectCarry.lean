module

public import UnitDistance.MixedTower.Relations.Trace
public import Mathlib.Tactic.FieldSimp

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

/-! An additive carry for the square-root sign would make −1 a
quadratic norm. For a sign eigenvector t over the quadratic field,
the ratio t / τ(t) has norm −1. This avoids computing local symbols
for the other eighty pairs. -/

noncomputable section
open UnitDistance.MixedTower.Relations

namespace UnitDistance.BinaryTower.DirectRelations

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    [CharZero Ω] {u : K} {r : Ω}

theorem carry_norm (hr : r^2 = algebraMap K Ω u) (hr0 : r ≠ 0)
    (z c : Gal(Ω/K) → ZMod 2) (hc : Continuous c)
    (hz : ∀ g : Gal(Ω/K), z g = 0 ↔ g r = r)
    (hadd : ∀ g h : Gal(Ω/K), c (g*h) = c g + c h + z g * z h) :
    ∃ a b : K, a^2 - u*b^2 = -1 := by
  classical
  by_cases h : ∀ g : Gal(Ω/K), g r = r
  · obtain ⟨a,ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed
      (k := K) (K := Ω) r).mpr h
    have h0 : a ≠ 0 := fun hh => hr0 (ha.symm.trans (by rw [hh,map_zero]))
    have he : a^2 = u := (algebraMap K Ω).injective (by rw [map_pow,ha,hr])
    refine ⟨0,a⁻¹,?_⟩
    rw [← he,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ h0)]
    simp
  push Not at h
  obtain ⟨τ,hτ⟩ := h
  have ht : τ r = -r := by
    apply Or.resolve_left _ hτ
    rw [← sq_eq_sq_iff_eq_or_eq_neg,← map_pow,hr,τ.commutes]
  have ht2 : (τ*τ) r = r := by rw [AlgEquiv.mul_apply,ht,map_neg,ht,neg_neg]
  have zt : z τ = 1 := by
    have hn := mt (hz τ).mp hτ
    exact (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide +kernel) _ hn
  have hct : c (τ*τ) ≠ 0 := by
    rw [hadd,zt]
    exact (show ∀ x : ZMod 2, x+x+1*1≠0 by decide +kernel) _
  have ha (g h : Gal(Ω/K)) (hg : g r = r) (_ : h r = r) :
      c (g*h) = c g + c h := by
    rw [hadd,(hz g).mpr hg,zero_mul,add_zero]
  obtain ⟨t,t0,hact⟩ := sign_eigenvector r c hc ha ⟨_,ht2,hct⟩
  have tv : τ t ≠ 0 := (map_ne_zero_iff τ τ.injective).mpr t0
  have ht' : τ (τ t) = -t := (hact _ ht2).trans (ite_eq_right hct)
  let w := t / τ t
  have hw (g : Gal(Ω/K)) (hg : g r = r) : g w = w := by
    let s := τ⁻¹ * (g * τ)
    have hs : s r = r := by
      change τ.symm (g (τ r)) = r
      rw [τ.symm_apply_eq,ht,map_neg,hg]
    have hs' : τ * s = g * τ := by simp [s]
    have he : c s = c g := by
      have h1 := congrArg c hs'
      rw [hadd τ s,hadd g τ,(hz s).mpr hs,(hz g).mpr hg,mul_zero,zero_mul,add_zero,add_zero,
        add_comm (c g)] at h1
      exact add_left_cancel h1
    have hv : g (τ t) = τ (s t) := by
      change (g*τ) t = (τ*s) t
      rw [hs']
    rw [show w = t / τ t from rfl,map_div₀,hv,hact _ hg,hact _ hs,he]
    split <;> simp
  obtain ⟨a,b,ha,hb⟩ := two_conjugates hr hr0 τ ht w hw
  refine ⟨a,b,(algebraMap K Ω).injective ?_⟩
  have hn : w * τ w = -1 := by
    unfold w
    rw [map_div₀,ht']
    field_simp
  rw [hb,ha,← sq_sub_sq,mul_pow,hr] at hn
  rw [map_sub,map_pow,map_mul,map_pow,map_neg,map_one,mul_comm (algebraMap K Ω u)]
  exact hn

end UnitDistance.BinaryTower.DirectRelations
