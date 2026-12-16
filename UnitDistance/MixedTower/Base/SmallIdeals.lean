module

public import UnitDistance.MixedTower.Base.Census

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-!
# Principalizing the prime ideals in the Minkowski census
-/

noncomputable section
open NumberField IsDedekindDomain UnitDistance.NumberFieldAnalysis UnitDistance.Sqrt241.Genus
open scoped nonZeroDivisors
namespace UnitDistance.MixedTower.Base

variable {B : Type} [Field B] [NumberField B]

def Principalizable (I : Ideal (𝓞 B)) : Prop :=
  ∃ (a : 𝓞 B) (J : Ideal (𝓞 B)) (k : ℕ),
    a ≠ 0 ∧ (30 : 𝓞 B)^k ∈ J ∧ I * J = Ideal.span {a}

theorem Principalizable.of_norm {P : Ideal (𝓞 B)} (h0 : P ≠ ⊥) {a : 𝓞 B}
    (ha : a ∈ P) {k : ℕ} (hn : Algebra.norm ℤ a = (P.absNorm : ℤ) * 2^k) :
    Principalizable P := by
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr ha)
  have hp := Ideal.absNorm_pos_of_nonZeroDivisors
    (⟨P,mem_nonZeroDivisors_iff_ne_zero.mpr h0⟩ : (Ideal (𝓞 B))⁰)
  change 0 < P.absNorm at hp
  have hnorm : J.absNorm = 2^k := by
    apply Nat.eq_of_mul_eq_mul_left hp
    rw [← map_mul,← hJ,Ideal.absNorm_span_singleton,hn,Int.natAbs_mul,Int.natAbs_pow]
    simp
  refine ⟨a,J,k,?_,?_,hJ.symm⟩
  · intro e
    rw [e,Algebra.norm_zero] at hn
    have : (0 : ℤ) < (P.absNorm : ℤ)*2^k := by positivity
    exact this.ne hn
  · have h := Ideal.absNorm_mem J
    rw [hnorm,Nat.cast_pow,Nat.cast_ofNat] at h
    rw [show (30 : 𝓞 B) = 2*15 by norm_num,mul_pow]
    exact J.mul_mem_right _ h

theorem Principalizable.of_mem {I : Ideal (𝓞 B)} (h : (30 : 𝓞 B) ∈ I) :
    Principalizable I := by
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr h)
  refine ⟨30,J,1,by norm_num,?_,hJ.symm⟩
  rw [pow_one,← Ideal.span_singleton_le_iff_mem,hJ]
  exact Ideal.mul_le_right

theorem norm_onO (σ : Gal(B/ℚ)) (x : 𝓞 B) :
    Algebra.norm ℤ (onO σ x) = Algebra.norm ℤ x := by
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int,Algebra.coe_norm_int,coe_onO,Algebra.norm_eq_of_algEquiv]

theorem norm_prod [IsGalois ℚ B] (x : 𝓞 B) :
    (Algebra.norm ℤ x : 𝓞 B) = ∏ σ : Gal(B/ℚ), onO σ x := by
  apply RingOfIntegers.ext
  have h := Algebra.norm_eq_prod_automorphisms ℚ (x : B)
  rw [← Algebra.coe_norm_int] at h
  simpa only [map_intCast,map_prod,coe_onO] using h

namespace Data
variable (D : Data B)
include D

theorem small_candidate (P : Ideal (𝓞 B)) [hP : P.IsPrime] (h0 : P ≠ ⊥)
    (h : (30 : 𝓞 B) ∉ P) (hl : P.absNorm < 343) : candidate P.absNorm := by
  have := D.galois
  have : P.IsMaximal := hP.isMaximal h0
  obtain ⟨p,n,hn,hpP,hp,he⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  have : Fact p.Prime := ⟨hp⟩
  have := lies_over hp P hpP
  have h5 : 5 < p := by
    by_contra! hle
    apply h
    have hd : (p : ℤ) ∣ 30 := by
      have h2 := hp.two_le
      interval_cases p <;> first | decide | exact absurd hp (by decide)
    simpa using (intCast_mem_iff (p := p) P 30).mpr hd
  have hn' : n = 1 ∨ n = 2 := by
    have h7 : 7 ≤ p := by
      by_contra! hh
      have : p = 6 := by omega
      subst p
      exact (by decide : ¬ Nat.Prime 6) hp
    have h3 : n < 3 := by
      by_contra! hh
      have h7' := (Nat.pow_le_pow_left h7 3).trans (Nat.pow_le_pow_right hp.pos hh)
      rw [he] at hl
      omega
    omega
  have frob (x : 𝓞 B) : x^P.absNorm - x ∈ P := by
    have hq := pow_prime_pow_sub_mem (p := p) P x 1
    rwa [mul_one,Ideal.inertiaDegIn_eq_inertiaDeg (rationalPrimeIdeal p) P Gal(B/ℚ),
      Ideal.pow_inertiaDeg] at hq
  have hq1 : P.absNorm % 4 = 1 := by
    have ho : Odd P.absNorm := he.symm ▸ (hp.odd_of_ne_two (by omega)).pow
    obtain ⟨m,hm⟩ := ho
    by_contra hne
    have he' : D.iO^P.absNorm = -D.iO := by
      rw [show P.absNorm = 2*(2*(P.absNorm/4)+1)+1 by omega,pow_succ,pow_mul,D.iO_sq,
        pow_succ,pow_mul]
      norm_num
    have hmem := frob D.iO
    rw [he'] at hmem
    have hx : (2 : 𝓞 B) = D.iO*(-D.iO-D.iO) := by linear_combination 2 * D.iO_sq
    apply h
    rw [show (30 : 𝓞 B) = 15*2 by norm_num,hx]
    exact P.mul_mem_left _ (P.mul_mem_left _ hmem)
  have hlast : (p : ℤ) ∣ (-15 : ℤ)^((P.absNorm-1)/4)-1 := by
    have hx := frob D.zO
    have he' : D.zO^P.absNorm = (-15)^((P.absNorm-1)/4) * D.zO := calc
      _ = D.zO^(4*((P.absNorm-1)/4)+1) := by congr 1; omega
      _ = _ := by rw [pow_succ,pow_mul,D.zO_four]
    rw [he',← sub_one_mul] at hx
    rcases hP.mem_or_mem hx with e|e
    · apply (intCast_mem_iff (p := p) P _).mp
      simpa using e
    · exfalso
      apply h
      rw [show (30 : 𝓞 B) = -2 * D.zO^4 by rw [D.zO_four]; ring]
      exact P.mul_mem_left _ (P.pow_mem_of_mem e 4 (by decide))
  unfold candidate
  rw [show P.absNorm.minFac = p by rw [he,hp.pow_minFac hn.ne']]
  exact ⟨h5,by rcases hn' with rfl|rfl <;> simp [he],hq1,hlast⟩

theorem small_prime (P : Ideal (𝓞 B)) [P.IsPrime] (h0 : P ≠ ⊥) (hl : P.absNorm < 343) :
    Principalizable P := by
  have := D.galois
  by_cases h : (30 : 𝓞 B) ∈ P
  · exact Principalizable.of_mem h
  obtain ⟨x,k,hx⟩ := witness P.absNorm hl (D.small_candidate P h0 h hl)
  have hn := (D.norm_eval8 x).trans hx
  have hmem : (∏ σ : Gal(B/ℚ), onO σ (D.eval8 x)) ∈ P := by
    rw [← norm_prod,hn,Int.cast_mul,Int.cast_natCast]
    exact P.mul_mem_right _ (Ideal.absNorm_mem P)
  obtain ⟨σ,_,hσ⟩ := Ideal.IsPrime.prod_mem_iff.mp hmem
  exact Principalizable.of_norm h0 hσ ((norm_onO _ _).trans hn)

end Data
end UnitDistance.MixedTower.Base
