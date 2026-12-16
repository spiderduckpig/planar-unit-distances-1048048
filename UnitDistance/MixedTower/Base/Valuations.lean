module

public import UnitDistance.MixedTower.Base.ClassGroup
public import UnitDistance.Upstream.Yamaguchi.ClassFieldTheory.AlgebraicNumberTheory.SUnit.Rank

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-!
# Prescribing valuations and clearing even orders
-/

noncomputable section
open NumberField IsDedekindDomain FractionalIdeal WithZero
open scoped nonZeroDivisors Classical
namespace UnitDistance.MixedTower.Base.Data

variable {B : Type} [Field B] [NumberField B] (D : Data B)
include D

/-- A global element with the prescribed integral orders, away from S. -/
theorem principal_valuation (I : Ideal (𝓞 B)) (hI : I ≠ ⊥) :
    ∃ a : Bˣ, ∀ v : HeightOneSpectrum (𝓞 B), v ∉ S B →
      v.valuation B (a : B) = exp (-count B v I) := by
  obtain ⟨a,J,k,ha,hJ,h⟩ := D.principalize I hI
  have ha0 : (a : B) ≠ 0 := (RingOfIntegers.coe_eq_zero_iff.not.mpr ha)
  have hJ0 : J ≠ ⊥ := by
    intro e
    rw [e,Ideal.mem_bot] at hJ
    exact pow_ne_zero k (by norm_num : (30 : 𝓞 B) ≠ 0) hJ
  refine ⟨Units.mk0 (a : B) ha0,fun v hv => ?_⟩
  have h0 : count B v (J : FractionalIdeal (𝓞 B)⁰ B) = 0 := by
    rw [count_coe _ _ hJ0,Nat.cast_eq_zero,Ideal.count_associates_factors_eq hJ0
      v.isPrime v.ne_bot,Multiset.count_eq_zero]
    intro hm
    have hle := ((Ideal.mem_normalizedFactors_iff hJ0).mp hm).2
    exact hv (v.isPrime.mem_of_pow_mem k (hle hJ))
  rw [SUnitGroup.valuation_eq_exp_neg_count]
  change exp (-count B v (spanSingleton (𝓞 B)⁰ (algebraMap (𝓞 B) B a))) = _
  rw [← coeIdeal_span_singleton,← h,coeIdeal_mul,count_mul _ _
    (coeIdeal_ne_zero.mpr hI) (coeIdeal_ne_zero.mpr hJ0),h0,add_zero]

theorem uniformizer (w : HeightOneSpectrum (𝓞 B)) :
    ∃ a : Bˣ, ∀ v : HeightOneSpectrum (𝓞 B), v ∉ S B →
      v.valuation B (a : B) = if w = v then exp (-1) else 1 := by
  obtain ⟨a,ha⟩ := D.principal_valuation w.asIdeal w.ne_bot
  refine ⟨a,fun v hv => ?_⟩
  rw [ha v hv,count_maximal]
  split <;> simp

theorem prescribe (e : HeightOneSpectrum (𝓞 B) → ℤ) (he : (Function.support e).Finite) :
    ∃ a : Bˣ, ∀ v : HeightOneSpectrum (𝓞 B), v ∉ S B →
      v.valuation B (a : B) = exp (-e v) := by
  choose f hf using D.uniformizer
  refine ⟨∏ w ∈ he.toFinset, f w ^ e w,fun v hv => ?_⟩
  simp only [Units.coe_prod,Units.val_zpow_eq_zpow_val,map_prod,map_zpow₀,fun w => hf w v hv]
  by_cases h : v ∈ he.toFinset
  · rw [Finset.prod_eq_single_of_mem v h]
    · simp [← exp_zsmul]
    · intro w _ hw; simp [hw]
  · have h0 : e v = 0 := not_ne_iff.mp (fun hn => h (he.mem_toFinset.mpr hn))
    rw [Finset.prod_eq_one (fun w hw => by
      have : w ≠ v := fun he => h (he ▸ hw)
      simp [this]),h0]
    simp

theorem adjust (x : Bˣ) (hx : ∀ v : HeightOneSpectrum (𝓞 B), v ∉ S B →
    IsSquare (v.valuation B (x : B))) :
    ∃ a : Bˣ, x * a^2 ∈ SUnitGroup (K := B) (SFin B) := by
  let I := spanSingleton (𝓞 B)⁰ (x : B)
  let e := fun v => (-count B v I) / 2
  have he : (Function.support e).Finite := by
    have h := FractionalIdeal.finite_factors I
    rw [Filter.eventually_cofinite] at h
    apply h.subset
    intro v hv h0
    exact hv (by simp [e,h0])
  obtain ⟨a,ha⟩ := D.prescribe e he
  refine ⟨a,?_⟩
  rw [mem_SUnitGroup_iff]
  intro v hv
  have hv' : v ∉ S B := fun h => hv ((S_finite B).mem_toFinset.mpr h)
  have hval : v.valuation B (x : B) = exp (-count B v I) :=
    SUnitGroup.valuation_eq_exp_neg_count _ _
  obtain ⟨u,hu⟩ := hx v hv'
  rw [hval] at hu
  have h0 : u ≠ 0 := by intro h; simp [h] at hu
  rw [← exp_log h0,← exp_add,exp_inj] at hu
  have hh : e v = log u := by unfold e; omega
  rw [Units.val_mul,Units.val_pow_eq_pow_val,map_mul,map_pow,hval,ha v hv',hh,sq,← exp_add,
    ← exp_add,hu]
  rw [show log u + log u + (-log u + -log u) = 0 by ring,exp_zero]

end UnitDistance.MixedTower.Base.Data
