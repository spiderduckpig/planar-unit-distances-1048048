module

public import UnitDistance.BinaryTower.FourDifferent

@[expose] public section

/-! Checking the different prime by prime suffices. -/
namespace UnitDistance.BinaryTower.ProfileSix.Ramification
open NumberField NumberFieldAnalysis UniqueFactorizationMonoid Real
open scoped Classical
set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2500000
noncomputable section

variable {B K : Type} [Field B] [Field K] [NumberField B] [NumberField K] [Algebra B K]

theorem count_scale {A : Type*} [DecidableEq A] (P : A) (n : ℕ) (l : Multiset A) :
    (n • l).count P = n * l.count P := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul,Multiset.count_add,ih,Nat.succ_mul]

def order (P I : Ideal (𝓞 K)) := (normalizedFactors I).count P

theorem order_pow (P I : Ideal (𝓞 K)) (n : ℕ) : order P (I^n) = n * order P I := by
  rw [order,order,normalizedFactors_pow,count_scale]

def Control (K : Type) [Field K] [NumberField K] [Algebra B K]
    (d : Fin 4 → Debit.Prime B) : Prop :=
  ∀ P : Ideal (𝓞 K), P ∈ normalizedFactors (differentIdeal (𝓞 B) (𝓞 K)) →
    ∃ i, P.LiesOver (d i).asIdeal ∧
      denominator * order P (differentIdeal (𝓞 B) (𝓞 K)) ≤
        exponents i * P.ramificationIdx (𝓞 B)

theorem general (d : Fin 4 → Debit.Prime B) (denominator : ℕ) (exponents : Fin 4 → ℕ)
    (h : ∀ P : Ideal (𝓞 K), P ∈ normalizedFactors (differentIdeal (𝓞 B) (𝓞 K)) →
      ∃ i, P.LiesOver (d i).asIdeal ∧
        denominator * order P (differentIdeal (𝓞 B) (𝓞 K)) ≤ exponents i * P.ramificationIdx (𝓞 B)) :
    differentIdeal (𝓞 B) (𝓞 K) ^ denominator ∣ ∏ i, above K (d i) ^ exponents i := by
  let D := differentIdeal (𝓞 B) (𝓞 K)
  let F (i : Fin 4) := above K (d i) ^ exponents i
  have ha (i : Fin 4) : above K (d i) ≠ 0 := Ideal.map_ne_bot_of_ne_bot (d i).ne_bot
  have hf (i : Fin 4) : F i ≠ 0 := pow_ne_zero _ (ha i)
  have ht : ∏ i, F i ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hf i)
  have hD : D ≠ 0 := differentIdeal_ne_bot
  change D^denominator ∣ ∏ i, F i
  refine (dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero denominator hD) ht).mpr
    (Multiset.le_iff_count.mpr (fun P => ?_))
  change order P (D^denominator) ≤ order P (∏ i, F i)
  rw [order_pow]
  by_cases hp : P ∈ normalizedFactors D
  · obtain ⟨i,hi,he⟩ := h P hp
    letI := hi
    have hu : order P (F i) ≤ order P (∏ j, F j) :=
      Multiset.le_iff_count.mp ((dvd_iff_normalizedFactors_le_normalizedFactors (hf i) ht).mp
        (Finset.dvd_prod_of_mem F (Finset.mem_univ i))) P
    apply le_trans _ hu
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
      (d i).asIdeal P (ha i)] at he
    unfold F
    rw [order_pow]
    exact he
  · rw [show order P D = 0 from Multiset.count_eq_zero.mpr hp,mul_zero]
    exact Nat.zero_le _

theorem root_bound (M : BaseData B) (hB : (discr B).natAbs ≤ baseDisc)
    (d : Fin 4 → Debit.Prime B) (hn : ∀ i, Debit.norm (d i) = 64) (h : Control K d) :
    log (rootDiscriminant K) ≤ Analytic.Six.ℓ :=
  bound M.degree hB d hn (general d denominator exponents h)

end
end UnitDistance.BinaryTower.ProfileSix.Ramification
