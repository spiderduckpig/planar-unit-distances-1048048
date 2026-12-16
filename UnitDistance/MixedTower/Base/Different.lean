module

public import UnitDistance.MixedTower.Base.Small
public import Mathlib.NumberTheory.NumberField.Discriminant.Different

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-!
# Trace interpolation and the different

Multiplication by each difference of conjugate quadratic generators
preserves integrality of weighted trace sums. Their product kills all
but one summand, proving the upper bound on the different directly.
-/

noncomputable section
open NumberField FractionalIdeal
open scoped nonZeroDivisors
namespace UnitDistance.MixedTower.Base

variable {B : Type} [Field B] [NumberField B]

def IntegralSums (f : Gal(B/ℚ) → B) : Prop :=
  ∀ a : 𝓞 B, IsIntegral ℤ (∑ σ : Gal(B/ℚ), f σ * σ a)

theorem IntegralSums.step {f : Gal(B/ℚ) → B} (h : IntegralSums f)
    (x y : 𝓞 B) : IntegralSums (fun σ => f σ * (σ x + y)) := by
  intro a
  convert (h (x*a)).add (y.2.mul (h a)) using 1
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [map_mul]
  ring!

theorem IntegralSums.start [IsGalois ℚ B] {x : B}
    (h : x ∈ dual ℤ ℚ (1 : FractionalIdeal (𝓞 B)⁰ B)) :
    IntegralSums (fun σ => σ x) := by
  intro a
  have ham : (a : B) ∈ (1 : FractionalIdeal (𝓞 B)⁰ B) :=
    (mem_one_iff _).mpr ⟨a,rfl⟩
  obtain ⟨n,hn⟩ := (mem_dual one_ne_zero).mp h a ham
  rw [Algebra.traceForm_apply] at hn
  have he : (∑ σ : Gal(B/ℚ), σ x * σ a) = (n : B) := by
    simp_rw [← map_mul]
    rw [← trace_eq_sum_automorphisms,← hn]
    simp
  rw [he]
  exact isIntegral_intCast _

theorem IntegralSums.finish {f : Gal(B/ℚ) → B} (h : IntegralSums f)
    (h0 : ∀ σ, σ ≠ 1 → f σ = 0) : IsIntegral ℤ (f 1) := by
  have h1 := h 1
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)] at h1
  · simpa using h1
  · intro σ _ hσ
    rw [h0 σ hσ,zero_mul]

namespace Data
variable (D : Data B)

def delta : 𝓞 B := 2 * D.zO^3

@[simp] theorem coe_delta : (D.delta : B) = 2 * D.z^3 := by
  simp only [delta,map_mul,map_pow,map_ofNat,coe_zO]

theorem delta_four : D.delta^4 = (-54000 : 𝓞 B) := by
  rw [delta,mul_pow,← pow_mul,pow_mul' D.zO 3 4,D.zO_four]
  ring

theorem isolate (σ : Gal(B/ℚ)) (hσ : σ ≠ 1) :
    (σ D.i + D.i) * (σ D.omega + (D.omega - 1)) *
      (σ D.w + (D.w - (1 + (1+D.i)*D.omega))) = 0 := by
  have hi : (σ D.i)^2 = D.i^2 := by rw [← map_pow,D.i_sq,map_neg,map_one]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi with hi|hi
  swap
  · simp [hi]
  have ho : (σ D.omega)^2 = σ D.omega - 4 := by
    rw [← map_pow,D.omega_sq,map_sub,map_ofNat]
  have eo : (σ D.omega - D.omega)*(σ D.omega + (D.omega - 1)) = 0 := by
    linear_combination ho - D.omega_sq
  rcases mul_eq_zero.mp eo with eo|eo
  swap
  · rw [eo,mul_zero,zero_mul]
  have ho' := sub_eq_zero.mp eo
  have hw := congrArg σ D.w_sq
  simp only [map_pow,map_mul,map_add,map_sub,map_one,map_ofNat,hi,ho'] at hw
  have ew : (σ D.w - D.w)*(σ D.w + (D.w - (1 + (1+D.i)*D.omega))) = 0 := by
    linear_combination hw - D.w_sq
  rcases mul_eq_zero.mp ew with ew|ew
  · exfalso
    apply hσ
    apply D.ext_z hi
    rw [show D.z = 2*D.w - 1 - (1+D.i)*D.omega by unfold w; ring]
    simp only [map_sub,map_mul,map_add,map_one,map_ofNat,sub_eq_zero.mp ew,ho',hi,
      AlgEquiv.one_apply]
  · rw [ew,mul_zero]

theorem delta_mul_integral {x : B} (h : x ∈ dual ℤ ℚ (1 : FractionalIdeal (𝓞 B)⁰ B)) :
    IsIntegral ℤ ((D.delta : B) * x) := by
  have := D.galois
  have h1 := (IntegralSums.start h).step D.iO D.iO
  have h2 := h1.step D.omegaO (D.omegaO - 1)
  have h3 := h2.step D.wO (D.wO - (1 + (1+D.iO)*D.omegaO))
  have h4 := h3.finish (by
    intro σ hσ
    simp only [coe_iO,coe_omegaO,coe_wO,map_sub,map_add,map_mul,map_one]
    rw [mul_assoc (σ x),mul_assoc (σ x),D.isolate σ hσ,mul_zero])
  simp only [coe_iO,coe_omegaO,coe_wO,map_sub,map_add,map_mul,map_one,AlgEquiv.one_apply] at h4
  convert D.i_int.mul h4 using 1
  rw [D.coe_delta]
  rw [show D.w + (D.w - (1 + (1+D.i)*D.omega)) = D.z by unfold w; ring]
  rw [show D.omega + (D.omega - 1) = -D.z^2 by unfold omega; ring]
  linear_combination (2 * x * D.z^3) * D.i_sq

theorem delta_mem_different : D.delta ∈ differentIdeal ℤ (𝓞 B) := by
  have h : (D.delta : B) ∈ ((differentIdeal ℤ (𝓞 B)) : FractionalIdeal (𝓞 B)⁰ B) := by
    rw [coeIdeal_differentIdeal ℤ ℚ B (𝓞 B),mem_inv_iff (dual_ne_zero _ _ one_ne_zero)]
    intro x hx
    exact (mem_one_iff _).mpr ⟨⟨_,D.delta_mul_integral hx⟩,rfl⟩
  obtain ⟨d,hd,he⟩ := (mem_coeIdeal _).mp h
  exact (RingOfIntegers.ext he : d = D.delta) ▸ hd

theorem norm_delta : Ideal.absNorm (Ideal.span {D.delta}) = 2916000000 := by
  apply Nat.pow_left_injective (n := 4) (by decide)
  dsimp only
  rw [← map_pow,Ideal.span_singleton_pow,D.delta_four,Ideal.span_singleton_neg]
  have h := Ideal.absNorm_span_natCast (S := 𝓞 B) 54000
  rw [RingOfIntegers.rank,D.degree] at h
  norm_num at h ⊢
  exact h

include D in
theorem discr_dvd : (NumberField.discr B).natAbs ∣ 2916000000 := by
  rw [← absNorm_differentIdeal B (𝓞 B),← D.norm_delta]
  exact map_dvd _ (Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr D.delta_mem_different)))

end Data
end UnitDistance.MixedTower.Base
