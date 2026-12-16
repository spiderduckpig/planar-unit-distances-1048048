module

public import UnitDistance.MixedTower.Base.Labels.Values
public import UnitDistance.MixedTower.Base.Labels.Tame

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-!
# Completions and normalized valuations
-/

noncomputable section
open NumberField IsDedekindDomain WithZero LocalFieldTheory
open scoped ValuativeRel
namespace UnitDistance.MixedTower.Base

namespace Labels

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

theorem uniformizer_of_exp (v : Valuation K ℤᵐ⁰) [v.Compatible] {x : K}
    (h : v x = exp (-1 : ℤ)) : (localCompleteDVF K).valuation.IsUniformizer x := by
  let L := localCompleteDVF K
  have he : L.valuation.IsEquiv v := ValuativeRel.isEquiv (ValuativeRel.valuation K) v
  obtain ⟨t,ht⟩ := L.exists_uniformizer
  have hx : L.valuation x < 1 := by
    rw [he.lt_one_iff_lt_one,UnitDistance.Local.ValuedHaar.lt_one_iff_le_exp_neg_one,h]
  let X : L.valuationSubring := ⟨x,hx.le⟩
  have hm : X ∈ L.maximalIdeal := (L.mem_maximalIdeal_iff _).mpr hx
  rw [L.maximalIdeal_eq_span_uniformizer ht,Ideal.mem_span_singleton] at hm
  have hv : L.valuation x ≤ L.valuation t :=
    (Valuation.valuationSubring.integers (v:=L.valuation)).le_of_dvd hm
  have hr : L.valuation (t:K) ≤ L.valuation x := by
    rw [he.le_iff_le,h,← UnitDistance.Local.ValuedHaar.lt_one_iff_le_exp_neg_one,
      ← he.lt_one_iff_lt_one]
    exact ht.val_lt_one
  exact Valuation.IsUniformizer.iff.mpr ((le_antisymm hv hr).trans ht.val)

end Labels

abbrev completion {B : Type} [Field B] [NumberField B] (v : Place B) :=
  v.adicCompletion B

variable {B : Type} [Field B] [NumberField B]

abbrev compVal (v : Place B) : Valuation (completion v) ℤᵐ⁰ := Valued.v

theorem compVal_apply (v : Place B) (x : B) :
    compVal v (algebraMap B (completion v) x) = v.valuation B x :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v x

theorem compVal_equiv (v : Place B) :
    (localCompleteDVF (completion v)).valuation.IsEquiv (compVal v) :=
  ValuativeRel.isEquiv (ValuativeRel.valuation (completion v)) (compVal v)

theorem residue_card (v : Place B) :
    Nat.card (localCompleteDVF (completion v)).residueField = v.asIdeal.absNorm :=
  UnitDistance.Local.AdicResidue.residueCard_eq_absNorm (𝓞 B) B v

namespace Data
open Labels

variable (D : Data B)

theorem dyadic (k : Fin 4) : Local.Dyadic (completion (D.dyPlace k))
    (algebraMap B _ (D.dyPi k)) := by
  constructor
  · apply uniformizer_of_exp (compVal (D.dyPlace k))
    rw [compVal_apply,D.dyPi_val]
  · rw [← map_pow,(compVal_equiv _).eq_iff,map_pow,compVal_apply,D.dyPi_val]
    rw [← map_ofNat (algebraMap B (completion (D.dyPlace k))) 2,compVal_apply,D.dy_two]
  · rw [residue_card,D.dyPlace_norm]

def tamePi (k : Fin 3) : (completion (D.tmPlace k))ˣ :=
  Units.mk0 (algebraMap B _ (D.tmPi k)) (by
    intro h
    have he := compVal_apply (D.tmPlace k) (D.tmPi k)
    rw [h,map_zero,D.tmPi_val] at he
    exact exp_ne_zero he.symm)

def tameUnit (k : Fin 3) : (completion (D.tmPlace k))ˣ :=
  Units.mk0 (algebraMap B _ (D.tmUnit k)) (by
    intro h
    have he := compVal_apply (D.tmPlace k) (D.tmUnit k)
    rw [h,map_zero,D.tmUnit_val] at he
    exact zero_ne_one he)

theorem tamePi_val (k : Fin 3) : compVal (D.tmPlace k) (D.tamePi k) = exp (-1 : ℤ) :=
  (compVal_apply (D.tmPlace k) _).trans (D.tmPi_val k)

theorem tameUnit_val (k : Fin 3) : compVal (D.tmPlace k) (D.tameUnit k) = 1 :=
  (compVal_apply (D.tmPlace k) _).trans (D.tmUnit_val k)

end Data
end UnitDistance.MixedTower.Base
