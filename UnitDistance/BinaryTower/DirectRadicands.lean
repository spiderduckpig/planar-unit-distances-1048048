module

public import UnitDistance.BinaryTower.DirectEleven

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

/-! Each of the last two radicals has odd valuation at its own dyad
and zero valuation at the other. It remains to detect products of units. -/

noncomputable section
open WithZero NumberField IsDedekindDomain
open scoped NumberField
open UnitDistance.MixedTower.Relations

namespace UnitDistance.BinaryTower.DirectRelations

open Direct (A B unitA unitB up dyad4 dyad5)
open Direct.Square (word_inj wordB reprB kill_sq)
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
open Finset

theorem radical_dvd (j : Fin 11) : radical j ∣ (2 : 𝓞 B) := by
  revert j
  refine Fin.addCases (m:=9) (n:=2) ?_ ?_
  · intro i
    rw [radical,Fin.append_left]
    exact (units i).isUnit.dvd
  intro i
  rw [radical,Fin.append_right,← Ideal.mem_span_singleton,param_ideal]
  rw [← Ideal.span_singleton_le_iff_mem]
  rw [Direct.two_B]
  fin_cases i
  · exact Ideal.mul_le_left
  · exact Ideal.mul_le_right

theorem radical_ne (j : Fin 11) : d j ≠ 0 := by
  have hn : radical j ≠ 0 := by
    intro h
    exact (by norm_num : (2:𝓞 B) ≠ 0) (zero_dvd_iff.mp (h ▸ radical_dvd j))
  exact RingOfIntegers.coe_eq_zero_iff.not.mpr hn

theorem radical_valuation (j : Fin 11) (v : HeightOneSpectrum (𝓞 B)) (hv : v ∉ Support) :
    v.valuation B (d j) = 1 := by
  rw [d,HeightOneSpectrum.valuation_of_algebraMap,HeightOneSpectrum.intValuation_eq_one_iff]
  intro h
  obtain ⟨y,hy⟩ := radical_dvd j
  exact outside_dyads hv (hy.symm ▸ v.asIdeal.mul_mem_right y h)

theorem param_value (j : Fin 2) :
    (dyads j).valuation B (param j : B) = exp (-1 : ℤ) := by
  rw [HeightOneSpectrum.valuation_of_algebraMap,
    (dyads j).intValuation_eq_exp_neg_multiplicity (param_ne j),param_ideal,
    multiplicity_self (FiniteMultiplicity.of_prime_left (dyads j).prime (dyads j).ne_bot)]
  simp

theorem param_other {j l : Fin 2} (h : l ≠ j) :
    (dyads j).valuation B (param l : B) = 1 := by
  rw [HeightOneSpectrum.valuation_of_algebraMap,HeightOneSpectrum.intValuation_eq_one_iff]
  intro hm
  have hle := (Ideal.span_singleton_le_iff_mem _).mpr hm
  rw [param_ideal] at hle
  exact h (dyads_injective (HeightOneSpectrum.ext
    ((dyads l).isMaximal.eq_of_le (dyads j).isPrime.ne_top hle)))

theorem unit_value (v : HeightOneSpectrum (𝓞 B)) (u : (𝓞 B)ˣ) :
    v.valuation B (u.val : B) = 1 := by
  rw [HeightOneSpectrum.valuation_of_algebraMap,HeightOneSpectrum.intValuation_eq_one_iff]
  intro hm
  have h := (Ideal.span_singleton_le_iff_mem _).mpr hm
  rw [Ideal.span_singleton_eq_top.mpr u.isUnit] at h
  exact v.isPrime.ne_top (top_unique h)

theorem product_value (T : Finset (Fin 11)) :
    (∏ i ∈ T, d i) =
      ((∏ i ∈ frontBits (m:=9) (n:=2) T, units i).val : B) *
      ∏ i ∈ backBits (m:=9) (n:=2) T, (param i:B) := by
  change (∏ i ∈ T, algebraMap (𝓞 B) B (Fin.append uni param i)) = _
  rw [← map_prod,split_prod uni param T,map_mul,Units.coe_prod]
  simp only [map_prod,uni]

theorem independent (T : Finset (Fin 11)) (hT : T.Nonempty) :
    ¬ IsSquare (∏ i ∈ T, d i) := by
  intro hs
  rw [product_value] at hs
  have h : backBits (m:=9) (n:=2) T = ∅ := by
    apply eq_empty_of_forall_notMem
    intro j hj
    have hx := hs.map ((dyads j).valuation B)
    rw [map_mul,unit_value,one_mul,map_prod,prod_eq_single_of_mem j hj,param_value] at hx
    · exact no_square (show Odd (1:ℕ) from ⟨0,rfl⟩) (by simpa using hx)
    · intro l _ hl
      exact param_other hl
  rw [h,prod_empty,mul_one] at hs
  exact hT.ne_empty (split_empty (m:=9) (n:=2) (independent_units _ hs) h)

end UnitDistance.BinaryTower.DirectRelations
