module

public import UnitDistance.BinaryTower.CensusExponent
public import UnitDistance.NonGaloisPrimeTypes

@[expose] public section

/-! A lower bound on the number of primes above the six marked places.
All statements use actual ideal fibers and their ramification and residue
degrees. No Galois hypothesis over the rationals is needed. -/
namespace UnitDistance.BinaryTower.ProfileSix
open NumberField NumberFieldAnalysis Debit
open scoped Classical
set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2400000
noncomputable section

variable {B : Type} [Field B] [NumberField B] (K : Type) [Field K] [NumberField K]
    [Algebra B K]

def Doubled (v : Debit.Prime B) : Prop :=
  ∀ P : PrimeFiber B K v, P.1.asIdeal.ramificationIdx (𝓞 B) = 1 ∧
    P.1.asIdeal.inertiaDeg (𝓞 B) = 2

theorem relative_min (h : ∀ v : Debit.Prime B, 49 ≤ Debit.norm v) (P : Debit.Prime K) :
    49 ≤ Debit.norm P := by
  let v := P.under (𝓞 B)
  exact (h v).trans (primeFiber_norm_le B K v ⟨P,rfl⟩)

theorem doubled_norm {v : Debit.Prime B} (h : Doubled K v) (P : PrimeFiber B K v) :
    Debit.norm P.1 = Debit.norm v ^ 2 := by
  letI := primeFiber_liesOver B K v P
  letI : P.1.asIdeal.IsPrime := P.1.isPrime
  letI : P.1.asIdeal.IsMaximal := P.1.isPrime.isMaximal P.1.ne_bot
  letI : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  rw [Debit.norm,Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver P.1.asIdeal v.asIdeal v.isPrime v.ne_bot,
    Ideal.inertiaDeg'_eq_inertiaDeg,(h P).2]
  rfl

theorem marked_count {m n q : ℕ} (v : Fin m → Debit.Prime B) (hv : Function.Injective v)
    (hn : ∀ i, Debit.norm (v i) = q) (ht : ∀ i, Doubled K (v i))
    (hd : Module.finrank B K = 2*n) :
    m*n ≤ primeNormCount K (q^2) := by
  let f : (Σ i, PrimeFiber B K (v i)) → PrimeNormFiber K (q^2) :=
    fun p => ⟨p.2.val,by rw [← hn p.1]; exact doubled_norm K (ht p.1) p.2⟩
  have hi : Function.Injective f := by
    rintro ⟨i,P⟩ ⟨j,Q⟩ h
    have he : P.1 = Q.1 := congrArg Subtype.val h
    have hij : v i = v j := by rw [← P.2,← Q.2,he]
    obtain rfl := hv hij
    exact congrArg (Sigma.mk i) (Subtype.ext he)
  have he (i : Fin m) : Fintype.card (PrimeFiber B K (v i)) = n := by
    have hh := primeFiber_card_mul_of_uniform B K (v i) 1 2 (ht i)
    omega
  have hh := Nat.card_le_card_of_injective f hi
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma] at hh
  simpa only [primeNormCount,he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using hh

structure Marking (B : Type) [Field B] [NumberField B] where
  degree : Module.finrank ℚ B = 24
  lower : ∀ v : Debit.Prime B, 49 ≤ Debit.norm v
  seven : Fin 4 → Debit.Prime B
  eleven : Fin 2 → Debit.Prime B
  distinct₇ : Function.Injective seven
  distinct₁₁ : Function.Injective eleven
  norm₇ : ∀ i, Debit.norm (seven i) = 49
  norm₁₁ : ∀ i, Debit.norm (eleven i) = 121

variable {F : Type} [Field F] [NumberField F]
  [Algebra F K] [Algebra.IsQuadraticExtension F K]

theorem Marking.counts (M : Marking B)
    (h₇ : ∀ i, Doubled K (M.seven i)) (h₁₁ : ∀ i, Doubled K (M.eleven i)) :
    Counts F K := by
  have hd := primeFiber_card_mul_of_uniform B K (M.seven 0) 1 2 (h₇ 0)
  let n := Fintype.card (PrimeFiber B K (M.seven 0))
  have he : Module.finrank B K = 2*n := by unfold n; omega
  have hb := Module.finrank_mul_finrank ℚ B K
  have hf := Module.finrank_mul_finrank ℚ F K
  rw [M.degree,he] at hb
  rw [Algebra.IsQuadraticExtension.finrank_eq_two F K] at hf
  exact ⟨relative_min K M.lower,n,by omega,
    marked_count K M.seven M.distinct₇ M.norm₇ h₇ he,
    marked_count K M.eleven M.distinct₁₁ M.norm₁₁ h₁₁ he⟩

end
end UnitDistance.BinaryTower.ProfileSix
