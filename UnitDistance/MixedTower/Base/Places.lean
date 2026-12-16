module

public import UnitDistance.MixedTower.Base.Small
public import Mathlib.RingTheory.DedekindDomain.Factorization

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-!
# The seven finite places above 30
-/

noncomputable section
open IsDedekindDomain NumberField UnitDistance.NumberFieldAnalysis
open scoped Pointwise
namespace UnitDistance.MixedTower.Base

variable (B : Type) [Field B] [NumberField B]

def S := {v : HeightOneSpectrum (𝓞 B) | (30 : 𝓞 B) ∈ v.asIdeal}

theorem S_finite : (S B).Finite := by
  have h : Ideal.span {(30 : 𝓞 B)} ≠ 0 := by
    rw [Ideal.zero_eq_bot,Ne,Ideal.span_singleton_eq_bot]
    norm_num
  exact (Ideal.finite_factors h).subset fun v hv =>
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hv)

def SFin : Finset (HeightOneSpectrum (𝓞 B)) := (S_finite B).toFinset

variable {B}

@[simp] theorem mem_SFin_iff (v : HeightOneSpectrum (𝓞 B)) :
    v ∈ SFin B ↔ (30 : 𝓞 B) ∈ v.asIdeal := (S_finite B).mem_toFinset

theorem smul_mem_S_iff (σ : Gal(B/ℚ)) (P : Ideal (𝓞 B)) :
    (30 : 𝓞 B) ∈ σ • P ↔ (30 : 𝓞 B) ∈ P := by
  have h (τ : Gal(B/ℚ)) (Q : Ideal (𝓞 B)) (hQ : (30 : 𝓞 B) ∈ Q) :
      (30 : 𝓞 B) ∈ τ • Q := by
    have he : τ • (30 : 𝓞 B) = 30 := map_ofNat (onO τ) _
    simpa only [he] using Ideal.smul_mem_pointwise_smul τ _ Q hQ
  exact ⟨fun hx => by simpa using h σ⁻¹ _ hx,h σ _⟩

omit [NumberField B] in
theorem lies_over {p : ℕ} (hp : p.Prime) (P : Ideal (𝓞 B)) [P.IsPrime] (h : (p : 𝓞 B) ∈ P) :
    P.LiesOver (rationalPrimeIdeal p) := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  apply Ideal.IsMaximal.eq_of_le (inferInstance : (rationalPrimeIdeal p).IsMaximal)
    (Ideal.IsPrime.ne_top (inferInstance : (P.under ℤ).IsPrime))
  rw [rationalPrimeIdeal,Ideal.span_singleton_le_iff_mem]
  change algebraMap ℤ (𝓞 B) (p : ℤ) ∈ P
  simpa using h

namespace Data
variable (D : Data B)
include D

theorem norm_at {p e f : ℕ} (hp : p.Prime) (ht : Octic.LocalType B p e f)
    (v : HeightOneSpectrum (𝓞 B)) : (p : 𝓞 B) ∈ v.asIdeal ↔ v.asIdeal.absNorm = p^f := by
  have := D.galois
  have : Fact p.Prime := ⟨hp⟩
  have := v.isPrime
  have : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  constructor
  · intro hv
    have := lies_over hp _ hv
    rw [← Ideal.pow_inertiaDeg p v.asIdeal,
      ← Ideal.inertiaDegIn_eq_inertiaDeg (rationalPrimeIdeal p) v.asIdeal Gal(B/ℚ),ht.2]
  · intro hv
    have hf := Ideal.inertiaDegIn_ne_zero Gal(B/ℚ) (p := rationalPrimeIdeal p) (B := 𝓞 B)
    rw [ht.2] at hf
    simpa only [hp.pow_minFac hf] using primeNormFiber_minFac_mem B ⟨v,hv⟩

theorem count_two : primeNormCount B 2 = 4 := by
  have := D.galois
  have h := primeNormCount_mul_ramification_residue B 2 (by decide) 2 1 (by decide)
    D.type_two.1 D.type_two.2
  rw [D.degree,pow_one] at h
  omega

theorem count_nine : primeNormCount B 9 = 1 := by
  have := D.galois
  have h := primeNormCount_mul_ramification_residue B 3 (by decide) 4 2 (by decide)
    D.type_three.1 D.type_three.2
  rw [D.degree,show 3^2 = 9 by decide] at h
  omega

theorem count_five : primeNormCount B 5 = 2 := by
  have := D.galois
  have h := primeNormCount_mul_ramification_residue B 5 (by decide) 4 1 (by decide)
    D.type_five.1 D.type_five.2
  rw [D.degree,pow_one] at h
  omega

theorem mem_S_iff (v : HeightOneSpectrum (𝓞 B)) :
    v ∈ S B ↔ v.asIdeal.absNorm = 2 ∨ v.asIdeal.absNorm = 9 ∨ v.asIdeal.absNorm = 5 := by
  have := v.isPrime
  change (30 : 𝓞 B) ∈ v.asIdeal ↔ _
  rw [show (30 : 𝓞 B) = 2 * (3 * 5) by norm_num,
    v.isPrime.mul_mem_iff_mem_or_mem,v.isPrime.mul_mem_iff_mem_or_mem]
  have h2 := D.norm_at (by decide) D.type_two v
  have h3 := D.norm_at (by decide) D.type_three v
  have h5 := D.norm_at (by decide) D.type_five v
  norm_num at h2 h3 h5
  rw [h2,h3,h5]

theorem SFin_card : (SFin B).card = 7 := by
  let T (n : ℕ) := {v : HeightOneSpectrum (𝓞 B) | v.asIdeal.absNorm = n}
  have hT (n : ℕ) : (T n).Finite := Set.finite_coe_iff.mp (inferInstance : Finite (PrimeNormFiber B n))
  have hc (n : ℕ) : (T n).ncard = primeNormCount B n := (Nat.card_coe_set_eq _).symm
  have h1 : Disjoint (T 2) (T 9 ∪ T 5) := by
    rw [Set.disjoint_left]
    rintro v (h : v.asIdeal.absNorm = 2) (h' : v.asIdeal.absNorm = 9 ∨ v.asIdeal.absNorm = 5)
    omega
  have h2 : Disjoint (T 9) (T 5) := by
    rw [Set.disjoint_left]
    rintro v (h : v.asIdeal.absNorm = 9) (h' : v.asIdeal.absNorm = 5)
    omega
  have he : S B = T 2 ∪ (T 9 ∪ T 5) := Set.ext D.mem_S_iff
  rw [SFin,← Set.ncard_eq_toFinset_card _ (S_finite B),he,Set.ncard_union_eq h1 (hT _) ((hT _).union (hT _)),
    Set.ncard_union_eq h2 (hT _) (hT _),hc,hc,hc,D.count_two,D.count_nine,D.count_five]

theorem exists_five : ∃ v ∈ SFin B, v.asIdeal.absNorm = 5 := by
  have hn : 0 < Nat.card (PrimeNormFiber B 5) := by
    change 0 < primeNormCount B 5
    rw [D.count_five]; decide
  obtain ⟨v,hv⟩ := Classical.choice (Nat.card_pos_iff.mp hn).1
  exact ⟨v,(S_finite B).mem_toFinset.mpr ((D.mem_S_iff v).mpr (.inr (.inr hv))),hv⟩

end Data
end UnitDistance.MixedTower.Base
