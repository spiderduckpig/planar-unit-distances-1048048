module

public import UnitDistance.MixedTower.Base.Different
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-!
# The different and discriminant, exactly

For every integral a, Tr(za) is divisible by 30. The odd-prime
divisibility follows from z⁴ = −15, the evenness from pairing the terms
by a dyadic inertia involution. Thus −z/30 lies in the codifferent.
-/

noncomputable section
open NumberField FractionalIdeal UnitDistance.NumberFieldAnalysis UnitDistance.Sqrt241.Genus
open scoped nonZeroDivisors
namespace UnitDistance.MixedTower.Base.Data

variable {B : Type} [Field B] [NumberField B] (D : Data B)
include D

theorem sum_in_two (x : 𝓞 B) (P : Ideal (𝓞 B)) [P.IsPrime]
    [P.LiesOver (rationalPrimeIdeal 2)] : (∑ σ : Gal(B/ℚ), onO σ x) ∈ P := by
  have := D.galois
  let H := P.inertia Gal(B/ℚ)
  have hc : Nat.card H = 2 := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (rationalPrimeIdeal 2) P,D.type_two.1]
  have : Nontrivial H := by
    by_contra! h
    have hh := Nat.card_eq_one_iff_unique.mpr ⟨h,⟨(1 : H)⟩⟩
    omega
  obtain ⟨τ,hτ⟩ := exists_ne (1 : H)
  have ht : (τ : Gal(B/ℚ)) * τ = 1 := by
    have h : τ ^ 2 = 1 := by rw [← hc]; exact pow_card_eq_one'
    exact congrArg Subtype.val ((sq τ).symm.trans h)
  have h2 : (2 : 𝓞 B) ∈ P := by simpa using (intCast_mem_iff (p := 2) P 2).mpr (dvd_refl _)
  rw [← Ideal.Quotient.eq_zero_iff_mem,map_sum]
  apply Finset.sum_involution (fun σ _ => (τ : Gal(B/ℚ)) * σ)
  · intro σ _
    rw [onO_mul,← map_add,Ideal.Quotient.eq_zero_iff_mem]
    have h := Ideal.mem_inertia.mp τ.2 (onO σ x)
    change onO τ (onO σ x) - onO σ x ∈ P at h
    convert P.add_mem h (P.mul_mem_right (onO σ x) h2) using 1
    ring
  · intro σ _ _ h
    exact hτ (Subtype.ext (mul_right_cancel (h.trans (one_mul σ).symm)))
  · intros; exact Finset.mem_univ _
  · intros; rw [← mul_assoc,ht,one_mul]

theorem sum_in_odd (x : 𝓞 B) {p : ℕ} (P : Ideal (𝓞 B)) [hP : P.IsPrime]
    [P.LiesOver (rationalPrimeIdeal p)] (hp : (p : ℤ) ∣ -15) :
    (∑ σ : Gal(B/ℚ), onO σ (D.zO * x)) ∈ P := by
  apply Ideal.sum_mem
  intro σ _
  rw [map_mul]
  apply P.mul_mem_right
  apply hP.mem_of_pow_mem 4
  rw [← map_pow,D.zO_four,map_neg,map_ofNat]
  simpa using (intCast_mem_iff (p := p) P (-15)).mpr hp

theorem trace_multiple (a : 𝓞 B) :
    ∃ n : ℤ, Algebra.trace ℚ B (D.z * a) = 30 * n := by
  have := D.galois
  have hi : IsIntegral ℤ (Algebra.trace ℚ B (D.z * a)) :=
    Algebra.isIntegral_trace (D.zO.2.mul a.2)
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have he : (m : 𝓞 B) = ∑ σ : Gal(B/ℚ), onO σ (D.zO * a) := by
    apply RingOfIntegers.ext
    have h := congrArg (algebraMap ℚ B) hm
    rw [trace_eq_sum_automorphisms] at h
    simpa [map_sum,coe_onO] using h
  have h2 : (2 : ℤ) ∣ m := by
    obtain ⟨P,_,_⟩ := exists_prime_liesOver B 2
    apply (intCast_mem_iff (p := 2) P m).mp
    rw [he]
    exact D.sum_in_two _ P
  have h3 : (3 : ℤ) ∣ m := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    obtain ⟨P,_,_⟩ := exists_prime_liesOver B 3
    apply (intCast_mem_iff (p := 3) P m).mp
    rw [he]
    exact D.sum_in_odd _ P (p := 3) (by decide)
  have h5 : (5 : ℤ) ∣ m := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    obtain ⟨P,_,_⟩ := exists_prime_liesOver B 5
    apply (intCast_mem_iff (p := 5) P m).mp
    rw [he]
    exact D.sum_in_odd _ P (p := 5) (by decide)
  obtain ⟨n,rfl⟩ := (show (30 : ℤ) ∣ m by omega)
  exact ⟨n,by simpa using hm.symm⟩

theorem dual_generator : -D.z / 30 ∈ dual ℤ ℚ (1 : FractionalIdeal (𝓞 B)⁰ B) := by
  rw [mem_dual one_ne_zero]
  intro x hx
  obtain ⟨a,rfl⟩ := (mem_one_iff _).mp hx
  obtain ⟨n,hn⟩ := D.trace_multiple a
  refine ⟨-n,?_⟩
  rw [Algebra.traceForm_apply,show -D.z/30*(a : B) = (-1/30 : ℚ) • (D.z*a) by
    rw [Algebra.smul_def,map_div₀,map_neg,map_one,map_ofNat]; ring,map_smul,hn]
  simp [smul_eq_mul]
  ring

theorem different_eq : differentIdeal ℤ (𝓞 B) = Ideal.span {D.delta} := by
  apply le_antisymm _ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr D.delta_mem_different))
  intro d hd
  have h : (d : B) ∈ ((differentIdeal ℤ (𝓞 B)) : FractionalIdeal (𝓞 B)⁰ B) :=
    (mem_coeIdeal _).mpr ⟨d,hd,rfl⟩
  rw [coeIdeal_differentIdeal ℤ ℚ B (𝓞 B),mem_inv_iff (dual_ne_zero _ _ one_ne_zero)] at h
  obtain ⟨y,hy⟩ := (mem_one_iff _).mp (h _ D.dual_generator)
  apply Ideal.mem_span_singleton.mpr
  refine ⟨y,RingOfIntegers.ext ?_⟩
  simp only [map_mul,hy,D.coe_delta]
  linear_combination (d : B)/15 * D.z_four

theorem abs_discr : (NumberField.discr B).natAbs = 2916000000 := by
  rw [← absNorm_differentIdeal B (𝓞 B),D.different_eq,D.norm_delta]

theorem totallyComplex : IsTotallyComplex B := by
  refine ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.mp ?_⟩
  intro hw
  have f := (InfinitePlace.isReal_iff.mp hw).embedding
  have h := congrArg f D.i_sq
  rw [map_pow,map_neg,map_one] at h
  exact (sq_nonneg (f D.i)).not_gt (h.trans_lt (by norm_num))

theorem complexPlaces : InfinitePlace.nrComplexPlaces B = 4 := by
  have := D.totallyComplex
  have h := InfinitePlace.card_add_two_mul_card_eq_rank B
  rw [IsTotallyComplex.nrRealPlaces_eq_zero,D.degree] at h
  omega

theorem discr : NumberField.discr B = 2916000000 := by
  have h := NumberField.sign_discr B
  rw [D.complexPlaces] at h
  norm_num at h
  have := D.abs_discr
  omega

end UnitDistance.MixedTower.Base.Data
