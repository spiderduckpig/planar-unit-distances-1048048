module

public import UnitDistance.BinaryTower.LocalDifferent
public import UnitDistance.BinaryTower.MarginDirect

@[expose] public section

/-! Bound the absolute root discriminant using the normalized upper breaks
3482793/2097151 and 108713/65535, each enlarged by 10⁻⁸. -/
namespace UnitDistance.BinaryTower.ProfileDirect.Ramification
open NumberField NumberFieldAnalysis UniqueFactorizationMonoid Real
open ProfileSix.Ramification (above order order_pow tower)
open scoped Classical
set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section

def denominator : ℕ := 2748735815700000000
def exponents : Fin 2 → ℕ := ![7313632628287358157,7308487376447358157]
def norms : Fin 2 → ℕ := ![256,1024]
def baseDisc : ℕ := 874216632400287967

theorem positive (i : Fin 2) : 0 < norms i := by
  exact (by decide : ∀ j : Fin 2, 0 < norms j) i

variable {B K : Type} [Field B] [Field K] [NumberField B] [NumberField K] [Algebra B K]

def Control (K : Type) [Field K] [NumberField K] [Algebra B K]
    (d : Fin 2 → Debit.Prime B) : Prop :=
  ∀ P : Ideal (𝓞 K), P ∈ UniqueFactorizationMonoid.normalizedFactors (differentIdeal (𝓞 B) (𝓞 K)) →
    ∃ i, P.LiesOver (d i).asIdeal ∧
      denominator * order P (differentIdeal (𝓞 B) (𝓞 K)) ≤
        exponents i * P.ramificationIdx (𝓞 B)

theorem general {r : ℕ} (d : Fin r → Debit.Prime B) (denominator : ℕ) (exponents : Fin r → ℕ)
    (h : ∀ P : Ideal (𝓞 K), P ∈ normalizedFactors (differentIdeal (𝓞 B) (𝓞 K)) →
      ∃ i, P.LiesOver (d i).asIdeal ∧
        denominator * order P (differentIdeal (𝓞 B) (𝓞 K)) ≤ exponents i * P.ramificationIdx (𝓞 B)) :
    differentIdeal (𝓞 B) (𝓞 K) ^ denominator ∣ ∏ i, above K (d i) ^ exponents i := by
  let D := differentIdeal (𝓞 B) (𝓞 K)
  let F (i : Fin r) := above K (d i) ^ exponents i
  have ha (i : Fin r) : above K (d i) ≠ 0 := Ideal.map_ne_bot_of_ne_bot (d i).ne_bot
  have hf (i : Fin r) : F i ≠ 0 := pow_ne_zero _ (ha i)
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

theorem bound (hd : Module.finrank ℚ B = 18)
    (hB : (discr B).natAbs ≤ baseDisc)
    (d : Fin 2 → Debit.Prime B) (hn : ∀ i, Debit.norm (d i) = norms i)
    (h : Control K d) :
    log (rootDiscriminant K) ≤ Analytic.D18.ℓ := by
  have ht := map_dvd Ideal.absNorm (general d denominator exponents (K:=K) h)
  have hn' (i : Fin 2) : Ideal.absNorm (above K (d i)) = norms i ^ Module.finrank B K := by
    rw [above,Ideal.absNorm_algebraMap,← IsFractionRing.finrank_eq (𝓞 B) B (𝓞 K) K]
    exact congrArg (fun m : ℕ => m ^ Module.finrank B K) (hn i)
  simp only [map_pow,map_prod,hn'] at ht
  have hp : (0:ℝ) < Ideal.absNorm (differentIdeal (𝓞 B) (𝓞 K)) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr differentIdeal_ne_bot))
  have hm : (Ideal.absNorm (differentIdeal (𝓞 B) (𝓞 K)) : ℝ) ^ denominator ≤
      ∏ i, ((norms i:ℝ) ^ Module.finrank B K) ^ exponents i := by
    exact_mod_cast Nat.le_of_dvd (Finset.prod_pos fun i _ =>
      pow_pos (pow_pos (positive i) _) _) ht
  have hl := log_le_log (pow_pos hp denominator) hm
  rw [log_pow,log_prod (fun i _ => pow_ne_zero _ (pow_ne_zero _
    (Nat.cast_ne_zero.mpr (positive i).ne')))] at hl
  simp only [log_pow,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,
    norms,exponents,Matrix.cons_val_zero,Matrix.cons_val_succ,Nat.cast_ofNat,
    show (256:ℝ) = 2^8 by norm_num,show (1024:ℝ) = 2^10 by norm_num] at hl
  have hbase : absoluteDiscriminant B ≤ (874216632400287967:ℝ) := by
    unfold absoluteDiscriminant
    unfold baseDisc at hB
    exact_mod_cast hB
  rw [tower (B:=B),rootDiscriminant,log_rpow (absoluteDiscriminant_pos B),←
    Module.finrank_mul_finrank ℚ B K,hd,Nat.cast_mul,Analytic.D18.ℓ]
  push_cast
  refine add_le_add ?_ ?_
  · linarith only [log_le_log (absoluteDiscriminant_pos B) hbase]
  · have he : (0:ℝ) < Module.finrank B K := Nat.cast_pos.mpr Module.finrank_pos
    unfold denominator at hl
    push_cast at hl
    field_simp
    linarith only [hl]

end
end UnitDistance.BinaryTower.ProfileDirect.Ramification
