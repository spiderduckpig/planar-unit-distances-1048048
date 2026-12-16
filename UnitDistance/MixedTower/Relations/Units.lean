module

public import UnitDistance.LocalAdicResidue
public import UnitDistance.Upstream.Yamaguchi.ValuedFieldTheory.Valuation.ValuedAdicComplete
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum

@[expose] public section
set_option maxHeartbeats 1200000

/-! # One unit detects all mod-two ramification at odd places -/

noncomputable section
open Polynomial IsLocalRing IsDedekindDomain
open scoped NumberField WithZero

namespace UnitDistance.MixedTower.Relations

private theorem principal_square {R : Type} [CommRing R] [IsLocalRing R]
    [HenselianRing R (maximalIdeal R)] (h2 : IsUnit (2 : R))
    (a : Rˣ) (ha : residue R (a : R) = 1) : IsSquare a := by
  let f : R[X] := X ^ 2 - C (a : R)
  have h0 : f.eval 1 ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff]
    simp [f, ha]
  have h1 : IsUnit (Ideal.Quotient.mk (maximalIdeal R) (f.derivative.eval 1)) := by
    apply IsUnit.map
    simpa [f, derivative_X_pow, one_add_one_eq_two] using h2
  obtain ⟨b,hb,_⟩ := HenselianRing.is_henselian f
    (monic_X_pow_sub_C _ (by decide)) 1 h0 h1
  have hh : b*b = (a : R) := sub_eq_zero.mp (by simpa [IsRoot, f, pow_two] using hb)
  have hu : IsUnit b := isUnit_of_mul_isUnit_left (y := b) (by rw [hh]; exact a.isUnit)
  exact ⟨hu.unit, Units.ext hh.symm⟩

private theorem units_detect (R : Type) [CommRing R] [IsLocalRing R]
    [HenselianRing R (maximalIdeal R)] [Finite (ResidueField R)]
    (h2 : IsUnit (2 : R)) :
    ∃ u : Rˣ, ∀ f : Rˣ →* Multiplicative (ZMod 2), f u = 1 → ∀ a, f a = 1 := by
  let g := Units.map (residue R).toMonoidHom
  obtain ⟨t,ht⟩ := IsCyclic.exists_generator (α := g.range)
  obtain ⟨u,hu⟩ := t.property
  refine ⟨u, fun f hf a => ?_⟩
  obtain ⟨m,hm⟩ := ht (g.rangeRestrict a)
  have he : g u ^ m = g a := by rw [hu]; exact congrArg Subtype.val hm
  have hg : g (a / u^m) = 1 := by rw [_root_.map_div, map_zpow, he, div_self']
  obtain ⟨b,hb⟩ := principal_square h2 (a / u^m) (congrArg Units.val hg)
  have hbb : ∀ z : Multiplicative (ZMod 2), z*z = 1 := by decide +kernel
  have h := congrArg f hb
  simpa [_root_.map_div, map_zpow, hf, hbb] using h

theorem detect_unit (K : Type) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (h2 : (2 : 𝓞 K) ∉ v.asIdeal) :
    ∃ u : (v.adicCompletion K)ˣ, u ∈ (v.adicCompletionIntegers K).units ∧
      ∀ f : (v.adicCompletion K)ˣ →* Multiplicative (ZMod 2), f u = 1 →
        ∀ a ∈ (v.adicCompletionIntegers K).units, f a = 1 := by
  let R := v.adicCompletionIntegers K
  have : Finite (IsLocalRing.ResidueField R) :=
    inferInstanceAs (Finite (Valued.ResidueField (v.adicCompletion K)))
  let V := ValuationTheory.Valuations.completeDVFOfCompleteValuedField
    (K := v.adicCompletion K) (Gamma := ℤᵐ⁰)
  have : HenselianRing R (maximalIdeal R) := V.henselianRing
  have hu : IsUnit (2 : R) := by
    apply (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰))).mpr
    have hv := (v.valuation_eq_one_iff_notMem (K := K)).mpr h2
    have h := (v.valuedAdicCompletion_eq_valuation' (algebraMap (𝓞 K) K 2)).trans hv
    change Valued.v (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K 2)) = 1 at h
    rw [← one_add_one_eq_two]
    change Valued.v (1 + 1 : v.adicCompletion K) = 1
    simpa [← one_add_one_eq_two] using h
  obtain ⟨u,h⟩ := units_detect R hu
  let e := R.toSubmonoid.unitsEquivUnitsType
  refine ⟨(e.symm u).1, (e.symm u).2, fun f hf a ha => ?_⟩
  let g := (f.comp R.units.subtype).comp e.symm.toMonoidHom
  have ht := h g hf (e ⟨a,ha⟩)
  change f (e.symm (e ⟨a,ha⟩)).val = 1 at ht
  rw [e.symm_apply_apply] at ht
  exact ht

end UnitDistance.MixedTower.Relations
