module

public import UnitDistance.BinaryTower.DirectNorms
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! Discriminant and Minkowski bounds for the degree-nine field. -/
namespace UnitDistance.BinaryTower.Direct
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 3000

open Polynomial NumberField NumberField.InfinitePlace
noncomputable section

theorem derivative_eval {R : Type*} [CommRing R] (x : R) :
    aeval x (derivative (poly ℤ)) = deriv.ev x := by
  simp [poly,H,deriv,V.ev,derivative_mul,map_ofNat]
  ring

theorem deriv_mem : deriv.ev root ∈ differentIdeal ℤ (𝓞 A) := by
  have h : Algebra.adjoin ℚ {algebraMap (𝓞 A) A root} = ⊤ := basis.adjoin_gen_eq_top
  have hm := aeval_derivative_mem_differentIdeal ℤ ℚ A root h
  have hroot : aeval root (poly ℤ) = 0 := by rw [eval_poly,eq_root]
  obtain ⟨q,hq⟩ := minpoly.isIntegrallyClosed_dvd (RingOfIntegers.isIntegral root) hroot
  rw [← derivative_eval,hq,derivative_mul,map_add,map_mul,map_mul,minpoly.aeval,zero_mul,add_zero]
  exact (differentIdeal ℤ (𝓞 A)).mul_mem_right _ hm

theorem disc_dvd : (discr A).natAbs ∣ 50485013 := by
  have h := Ideal.absNorm_dvd_absNorm_of_le
    ((Ideal.span_singleton_le_iff_mem _).mpr deriv_mem)
  rw [absNorm_differentIdeal A,Ideal.absNorm_span_singleton,norm_deriv] at h
  exact h

theorem disc_le : (discr A).natAbs ≤ 50485013 :=
  Nat.le_of_dvd (by decide) disc_dvd


theorem minkowski :
    (4 / Real.pi)^nrComplexPlaces A *
      (Nat.factorial (Module.finrank ℚ A) / (Module.finrank ℚ A:ℝ)^(Module.finrank ℚ A) *
        Real.sqrt |(discr A:ℝ)|) < 18 := by
  have hb : nrComplexPlaces A ≤ 4 := by
    have h := card_add_two_mul_card_eq_rank A
    rw [degree_A] at h
    omega
  have hd : |(discr A:ℝ)| ≤ 50485013 := by
    have h : ((discr A).natAbs : ℝ) ≤ 50485013 := by exact_mod_cast disc_le
    simpa using h
  have hs : Real.sqrt |(discr A:ℝ)| ≤ 7106 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num,hd.trans (by norm_num)⟩
  have hp : (4 / Real.pi)^nrComplexPlaces A ≤ (4 / (3.14:ℝ))^4 := by
    apply (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_d2.le) _).trans
    exact pow_le_pow_right₀ (by norm_num) hb
  rw [degree_A]
  apply lt_of_le_of_lt (mul_le_mul hp (mul_le_mul_of_nonneg_left hs (by positivity))
    (by positivity) (by positivity))
  norm_num [Nat.factorial]

end

end UnitDistance.BinaryTower.Direct
