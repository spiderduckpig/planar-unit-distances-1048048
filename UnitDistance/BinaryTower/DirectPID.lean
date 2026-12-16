module

public import UnitDistance.BinaryTower.DirectDisc
public import UnitDistance.BinaryTower.DirectSmall

@[expose] public section

/-! The degree-nine subfield has class number one. A separate norm test certifies each special generator as a prime. -/
namespace UnitDistance.BinaryTower.Direct
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open NumberField
open scoped nonZeroDivisors
noncomputable section

theorem small {P : Ideal (𝓞 A)} [hP : P.IsPrime] (h0 : P ≠ ⊥)
    (hl : P.absNorm < 18) :
    11 ≤ P.absNorm ∧ Submodule.IsPrincipal P := by
  let _ := hP.isMaximal h0
  obtain ⟨p,n,hn,hpP,hp,he⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  have h : Census p P.absNorm := by
    rw [he]
    exact census hp hn (.inl (by omega))
  rcases small_classify h0 hpP h with
    ⟨h,ha⟩ | ⟨h,ha⟩ | ⟨h,ha⟩ | ⟨h,ha⟩ | ⟨h,ha⟩
  all_goals exact ⟨by omega,⟨⟨_,ha⟩⟩⟩

instance principal : IsPrincipalIdealRing (𝓞 A) := by
  apply _root_.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hI h
  have hn := lt_of_le_of_lt h minkowski
  have h₁ : (I : Ideal (𝓞 A)).absNorm < 18 := by exact_mod_cast hn
  exact (small (nonZeroDivisors.coe_ne_zero I) h₁).2

theorem nonunit {I : Ideal (𝓞 A)} (hpos : 0 < I.absNorm) (ht : I ≠ ⊤) :
    11 ≤ I.absNorm := by
  obtain ⟨P,hP,hIP⟩ := Ideal.exists_le_maximal I ht
  have hle := Nat.le_of_dvd hpos (Ideal.absNorm_dvd_absNorm_of_le hIP)
  have h0 : P ≠ ⊥ := by
    intro he
    have hi : I = ⊥ := bot_unique (he ▸ hIP)
    rw [hi,Ideal.absNorm_bot] at hpos
    omega
  by_cases hl : P.absNorm < 18
  · exact (small h0 hl).1.trans hle
  · omega

theorem indivisible {n a b : ℕ} (hn : n ≤ 32 ∨ n = 343)
    (ha : 11 ≤ a) (hb : 11 ≤ b) (he : n = a*b) : False := by
  have h := Nat.mul_le_mul ha hb
  have h' := Nat.mul_le_mul_left a hb
  rcases hn with h₀|rfl
  · omega
  have hu : a ≤ 31 := by omega
  interval_cases a <;> omega

theorem maximal_of_norm {I : Ideal (𝓞 A)} (hl : 1 < I.absNorm)
    (hu : I.absNorm ≤ 32 ∨ I.absNorm = 343) : I.IsMaximal := by
  obtain ⟨P,hP,hIP⟩ := Ideal.exists_le_maximal I
    (fun h => hl.ne' (Ideal.absNorm_eq_one_iff.mpr h))
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr hIP
  have he := congrArg (Ideal.absNorm (S:=𝓞 A)) hJ
  rw [map_mul] at he
  have hp : 0 < P.absNorm := Nat.pos_of_ne_zero (fun h => by rw [h,zero_mul] at he; omega)
  have hj : 0 < J.absNorm := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at he; omega)
  have h' : J = ⊤ := by
    by_contra h
    exact indivisible hu (nonunit hp hP.ne_top) (nonunit hj h) he
  rwa [hJ,h',Ideal.mul_top]

def primeOf (v : V) : Ideal (𝓞 A) := Ideal.span {v.ev root}

theorem size_dyad4 : (primeOf dyad4).absNorm = 16 := by
  rw [primeOf,Ideal.absNorm_span_singleton,norm_dyad4]
  rfl

instance max_dyad4 : (primeOf dyad4).IsMaximal :=
  maximal_of_norm (by rw [size_dyad4]; decide) (by rw [size_dyad4]; decide)

theorem size_dyad5 : (primeOf dyad5).absNorm = 32 := by
  rw [primeOf,Ideal.absNorm_span_singleton,norm_dyad5]
  rfl

instance max_dyad5 : (primeOf dyad5).IsMaximal :=
  maximal_of_norm (by rw [size_dyad5]; decide) (by rw [size_dyad5]; decide)

theorem size_mark : (primeOf mark).absNorm = 27 := by
  rw [primeOf,Ideal.absNorm_span_singleton,norm_mark]
  rfl

instance max_mark : (primeOf mark).IsMaximal :=
  maximal_of_norm (by rw [size_mark]; decide) (by rw [size_mark]; decide)

theorem size_delta : (primeOf delta).absNorm = 343 := by
  rw [primeOf,Ideal.absNorm_span_singleton,norm_delta]
  rfl

instance max_delta : (primeOf delta).IsMaximal :=
  maximal_of_norm (by rw [size_delta]; decide) (by rw [size_delta]; decide)

end

end UnitDistance.BinaryTower.Direct
