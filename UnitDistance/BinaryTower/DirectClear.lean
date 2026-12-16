module

public import UnitDistance.BinaryTower.DirectDyadicPair
public import UnitDistance.Upstream.Yamaguchi.ClassFieldTheory.AlgebraicNumberTheory.SUnit.Rank

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

/-! Clear even valuations with the odd class number h. Prescribe h
times the desired orders, then replace x by x^h before correction.
This preserves the square class. Adapted from MixedTower.Base.Valuations. -/

noncomputable section
open WithZero NumberField IsDedekindDomain
open scoped NumberField
open UnitDistance.MixedTower.Relations

namespace UnitDistance.BinaryTower.DirectRelations

open FractionalIdeal
open Direct (B)
set_option backward.isDefEq.respectTransparency false
open scoped nonZeroDivisors Classical

def places : Finset (HeightOneSpectrum (𝓞 B)) := Finset.univ.image dyads

theorem places_iff (v : HeightOneSpectrum (𝓞 B)) : v ∈ places ↔ v ∈ Support := by
  simp [places,Support,Set.mem_range]

theorem places_card : places.card = 2 := by
  rw [places,Finset.card_image_of_injective _ dyads_injective,Finset.card_univ,Fintype.card_fin]

theorem place_power (w : HeightOneSpectrum (𝓞 B)) :
    ∃ a : Bˣ, ∀ v : HeightOneSpectrum (𝓞 B),
      v.valuation B (a : B) = if w=v then exp (-(classNumber B : ℤ)) else 1 := by
  obtain ⟨a,ha,he,hw⟩ := power_generator B w
  refine ⟨Units.mk0 (a:B) (RingOfIntegers.coe_eq_zero_iff.not.mpr ha),fun v => ?_⟩
  change v.valuation B (a:B) = _
  split
  · next h => subst v; exact he
  · next h =>
      rw [v.valuation_of_algebraMap,HeightOneSpectrum.intValuation_eq_one_iff]
      exact hw v (Ne.symm h)

theorem prescribe (e : HeightOneSpectrum (𝓞 B) → ℤ) (he : (Function.support e).Finite) :
    ∃ a : Bˣ, ∀ v : HeightOneSpectrum (𝓞 B),
      v.valuation B (a : B) = exp (e v * -(classNumber B : ℤ)) := by
  choose f hf using place_power
  refine ⟨∏ w ∈ he.toFinset, f w ^ e w,fun v => ?_⟩
  have hw (w : HeightOneSpectrum (𝓞 B)) : v.valuation B ((f w ^ e w : Bˣ) : B) =
      (if w = v then exp (-(classNumber B : ℤ)) else 1) ^ e w := by
    exact (congrArg (v.valuation B) (Units.val_zpow_eq_zpow_val (f w) (e w))).trans
      ((map_zpow₀ (v.valuation B) (f w : B) (e w)).trans (congrArg (· ^ e w) (hf w v)))
  rw [Units.coe_prod,map_prod]
  simp only [hw]
  by_cases h : v ∈ he.toFinset
  · rw [Finset.prod_eq_single_of_mem v h]
    · simp [← exp_zsmul]
    · intro w _ hw; simp [hw]
  · have h0 : e v = 0 := not_ne_iff.mp (fun hn => h (he.mem_toFinset.mpr hn))
    rw [Finset.prod_eq_one (fun w hw => by
      have : w ≠ v := fun he => h (he ▸ hw)
      simp [this]),h0]
    simp

theorem adjust (x : Bˣ) (hx : ∀ v : HeightOneSpectrum (𝓞 B), v ∉ Support →
    IsSquare (v.valuation B (x : B))) :
    ∃ a : Bˣ, x * a^2 ∈ SUnitGroup (K := B) places := by
  let I := spanSingleton (𝓞 B)⁰ (x : B)
  let e := fun v => (-count B v I) / 2
  have he : (Function.support e).Finite := by
    have h := FractionalIdeal.finite_factors I
    rw [Filter.eventually_cofinite] at h
    apply h.subset
    intro v hv h0
    exact hv (by simp [e,h0])
  obtain ⟨a,ha⟩ := prescribe e he
  obtain ⟨n,hn⟩ := Direct.classNumber_odd
  refine ⟨x^n*a,?_⟩
  rw [mem_SUnitGroup_iff]
  intro v hv
  have hv' : v ∉ Support := fun h => hv ((places_iff v).mpr h)
  have hval : v.valuation B (x : B) = exp (-count B v I) :=
    SUnitGroup.valuation_eq_exp_neg_count _ _
  obtain ⟨u,hu⟩ := hx v hv'
  rw [hval] at hu
  have h0 : u ≠ 0 := by intro h; simp [h] at hu
  rw [← exp_log h0,← exp_add,exp_inj] at hu
  have hh : e v = log u := by unfold e; omega
  rw [show x*(x^n*a)^2 = x^classNumber B * a^2 by
        rw [hn,pow_add,pow_one,Nat.mul_comm 2 n,pow_mul,mul_pow]; ac_rfl]
  rw [Units.val_mul,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,map_mul,map_pow,map_pow,
    hval,ha v,hh,← exp_nsmul,← exp_nsmul,← exp_add,hu]
  rw [nsmul_eq_mul,nsmul_eq_mul]
  push_cast
  rw [show (classNumber B : ℤ)*(log u+log u)+2*(log u * -(classNumber B : ℤ)) = 0 by ring,
    exp_zero]

end UnitDistance.BinaryTower.DirectRelations
