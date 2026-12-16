module

public import UnitDistance.BinaryTower.DirectConj
public import Mathlib.RingTheory.Ideal.Norm.RelNorm

@[expose] public section

/-! An absolute discriminant bound from the explicit integral quadratic generator. -/
namespace UnitDistance.BinaryTower.Direct
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open NumberField Polynomial
noncomputable section

theorem derivative_quad {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (x : S) (a : R) : aeval x (derivative (quad a)) = 2*x-1 := by
  simp [quad,one_add_one_eq_two,map_ofNat]

theorem relative_mem : 2*integralEta-1 ∈ differentIdeal (𝓞 A) (𝓞 B) := by
  have h : Algebra.adjoin A {algebraMap (𝓞 B) B integralEta} = ⊤ :=
    relativeBasis.adjoin_gen_eq_top
  have hm := aeval_derivative_mem_differentIdeal (𝓞 A) A B integralEta h
  have hr : aeval integralEta (quad (m.ev root)) = 0 := by
    simp only [quad,map_add,map_sub,map_pow,aeval_X,aeval_C]
    exact eta_onO
  have hint : IsIntegral (𝓞 A) integralEta :=
    ⟨quad (m.ev root),monic_quad _,by rw [← aeval_def,hr]⟩
  obtain ⟨q,hq⟩ := minpoly.isIntegrallyClosed_dvd hint hr
  rw [← derivative_quad integralEta (m.ev root),hq,derivative_mul,map_add,map_mul,map_mul,
    minpoly.aeval,zero_mul,add_zero]
  exact (differentIdeal (𝓞 A) (𝓞 B)).mul_mem_right _ hm

theorem integral_sqrt : (2*integralEta-1)^2 = algebraMap (𝓞 A) (𝓞 B) (delta.ev root) := by
  rw [delta_eq,map_sub,map_one,map_mul,map_ofNat]
  linear_combination 4*eta_onO

theorem relative_bound : (differentIdeal (𝓞 A) (𝓞 B)).absNorm ≤ 343 := by
  have h := pow_le_pow_left' (show Ideal.span {2*integralEta-1} ≤ differentIdeal (𝓞 A) (𝓞 B)
    from (Ideal.span_singleton_le_iff_mem _).mpr relative_mem) 2
  rw [Ideal.span_singleton_pow,integral_sqrt] at h
  have hm := Ideal.absNorm_dvd_absNorm_of_le h
  have he : (Ideal.span {algebraMap (𝓞 A) (𝓞 B) (delta.ev root)}).absNorm = 343^2 := by
    have he := Ideal.absNorm_algebraMap (𝓞 A) (𝓞 B) (primeOf delta)
    rw [size_delta,← IsFractionRing.finrank_eq (𝓞 A) A (𝓞 B) B,degree_relB,
      primeOf,Ideal.map_span,Set.image_singleton] at he
    exact he
  rw [map_pow,he] at hm
  have hle := Nat.le_of_dvd (by decide) hm
  by_contra! h₀
  have hv : 344^2 ≤ (differentIdeal (𝓞 A) (𝓞 B)).absNorm^2 := Nat.pow_le_pow_left h₀ 2
  exact (by decide : ¬ (344:ℕ)^2 ≤ 343^2) (hv.trans hle)

theorem disc_B : (discr B).natAbs ≤ 874216632400287967 := by
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow A (𝓞 A) B (𝓞 B),degree_relB]
  exact (Nat.mul_le_mul relative_bound (Nat.pow_le_pow_left disc_le 2)).trans (by decide)

end

end UnitDistance.BinaryTower.Direct
