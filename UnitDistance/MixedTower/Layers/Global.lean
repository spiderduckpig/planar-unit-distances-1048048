module

public import UnitDistance.MixedTower.Layers.Setup
public import UnitDistance.MixedTower.Local.Different

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
open NumberField IsDedekindDomain UnitDistance.NumberFieldAnalysis
open scoped Classical
namespace UnitDistance.MixedTower.Layers

variable {B K : Type} [Field B] [NumberField B] [Field K] [NumberField K] [Algebra B K]

open Polynomial
open scoped Pointwise

variable [IsGalois B K]

def derivativeProduct (B : Type) [Field B] [NumberField B] [Algebra B K]
    [IsGalois B K] (x : 𝓞 K) : 𝓞 K :=
  ∏ σ ∈ Finset.univ.erase (1 : Gal(K/B)), (x - σ • x)

theorem derivative_mem (x : 𝓞 K) : derivativeProduct B x ∈ differentIdeal (𝓞 B) (𝓞 K) := by
  by_cases hz : derivativeProduct B x = 0
  · rw [hz]; exact Ideal.zero_mem _
  have hf : ∀ σ : Gal(K/B), σ (x : K) = x → σ = 1 := by
    intro σ hσ
    by_contra h
    have hmem : σ ∈ Finset.univ.erase (1 : Gal(K/B)) :=
      Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩
    exact hz (Finset.prod_eq_zero hmem (sub_eq_zero.mpr (Subtype.ext hσ.symm)))
  have hi : Function.Injective (fun σ : Gal(K/B) => σ (x : K)) := by
    intro σ τ he
    apply inv_mul_eq_one.mp
    apply hf
    change σ⁻¹ (τ (x : K)) = _
    change σ (x : K) = τ x at he
    rw [← he]
    exact σ.symm_apply_apply _
  obtain ⟨ha,hm⟩ := Local.orbit_minpoly (K := B) (x : K) hi
  have hp := Local.orbit_derivative (K := B) (x : K) hm
  have hderiv : aeval x (derivative (minpoly (𝓞 B) x)) = derivativeProduct B x := by
    apply IsFractionRing.injective (𝓞 K) K
    have hia : IsIntegral (𝓞 B) x := Algebra.IsIntegral.isIntegral x
    change aeval (algebraMap (𝓞 K) K x) (derivative (minpoly B (algebraMap (𝓞 K) K x))) = _ at hp
    rw [minpoly.isIntegrallyClosed_eq_field_fractions B K hia,derivative_map,
      aeval_map_algebraMap,aeval_algebraMap_apply] at hp
    rw [derivativeProduct,map_prod,hp]
    refine Finset.prod_congr rfl fun σ _ => ?_
    rw [map_sub]
    rfl
  rw [← hderiv]
  exact aeval_derivative_mem_differentIdeal (𝓞 B) B K x ha

theorem derivative_smul (x : 𝓞 K) (τ : Gal(K/B)) :
    derivativeProduct B (τ • x) = τ • derivativeProduct B x := by
  let f : 𝓞 K →+* 𝓞 K := MulSemiringAction.toRingHom _ _ τ
  unfold derivativeProduct
  change _ = f _
  rw [map_prod]
  symm
  refine Finset.prod_equiv (MulAut.conj τ).toEquiv ?_ ?_
  · intro i
    simp only [Finset.mem_erase,Finset.mem_univ,and_true]
    change i ≠ 1 ↔ MulAut.conj τ i ≠ 1
    exact (map_ne_one_iff _ (MulAut.conj τ).injective).symm
  · intro i _
    rw [map_sub]
    change τ • x - τ • (i • x) = τ • x - (τ * i * τ⁻¹) • (τ • x)
    rw [mul_smul,inv_smul_smul,mul_smul]

theorem different_bound_conjugates {v : Place B} (P : PrimeFiber B K v)
    (x : 𝓞 K) (n : ℕ) (hx : derivativeProduct B x ∉ P.1.asIdeal ^ n)
    (Q : PrimeFiber B K v) : ¬ Q.1.asIdeal ^ n ∣ differentIdeal (𝓞 B) (𝓞 K) := by
  have := primeFiber_liesOver B K v P
  have := primeFiber_liesOver B K v Q
  have : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  have := P.1.isPrime
  have := Q.1.isPrime
  obtain ⟨τ,hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal P.1.asIdeal Q.1.asIdeal Gal(K/B)
  intro hd
  have hm := (Ideal.dvd_iff_le.mp hd) (derivative_mem (B := B) (τ • x))
  rw [derivative_smul,← hτ,Ideal.pointwise_smul_def,← Ideal.map_pow,
    ← Ideal.pointwise_smul_def] at hm
  exact hx (Ideal.smul_mem_pointwise_smul_iff.mp hm)

end UnitDistance.MixedTower.Layers
