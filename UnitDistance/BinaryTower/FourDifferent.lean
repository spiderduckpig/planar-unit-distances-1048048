module

public import UnitDistance.BinaryTower.LayerExponent
public import Mathlib.RingTheory.Ideal.Norm.RelNorm

@[expose] public section

/-!
# The four dyadic bounds imply the log root discriminant bound

All exponents are cleared by the common denominator. The four local
indices are 1 plus the respective cut plus 10⁻⁸. The integer powers
are kept symbolic throughout the norm comparison.
-/
namespace UnitDistance.BinaryTower.ProfileSix.Ramification
open NumberField NumberFieldAnalysis Real
open scoped Classical
set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section

def denominator : ℕ := 17698500000000
def exponents : Fin 4 → ℕ := ![40986000176985,45708300176985,45666500176985,45666500176985]
def baseDisc : ℕ := 44642894021286606693236521

theorem sum_exponents :
    (∑ i, (exponents i:ℝ)) / (4*denominator) =
      1 + (25/19 + 182/115 + 2*(128/81))/4 + 1/10^8 := by
  norm_num [Fin.sum_univ_succ,exponents,denominator]

variable {B K : Type} [Field B] [Field K] [NumberField B] [NumberField K] [Algebra B K]

theorem tower (B : Type) [Field B] [NumberField B] [Algebra B K] :
    log (rootDiscriminant K) = log (rootDiscriminant B) +
      log (Ideal.absNorm (differentIdeal (𝓞 B) (𝓞 K)) : ℝ) / Module.finrank ℚ K := by
  have hB : 0 < (Module.finrank ℚ B : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hK : 0 < (Module.finrank B K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have h0 : (Ideal.absNorm (differentIdeal (𝓞 B) (𝓞 K)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr differentIdeal_ne_bot)
  rw [rootDiscriminant,rootDiscriminant,log_rpow (absoluteDiscriminant_pos K),
    log_rpow (absoluteDiscriminant_pos B),absoluteDiscriminant,
    natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow B (𝓞 B) K (𝓞 K),
    Nat.cast_mul,Nat.cast_pow,← Module.finrank_mul_finrank ℚ B K,Nat.cast_mul]
  change _ * log (_ * absoluteDiscriminant B ^ Module.finrank B K) = _
  rw [log_mul h0 (pow_ne_zero _ (absoluteDiscriminant_pos B).ne'),Real.log_pow]
  field_simp
  <;> ring

def above (K : Type) [Field K] [NumberField K] [Algebra B K] (v : Debit.Prime B) :=
  Ideal.map (algebraMap (𝓞 B) (𝓞 K)) v.asIdeal

theorem upper_norm (d : Fin 4 → Debit.Prime B) (hn : ∀ i, Debit.norm (d i) = 64)
    (e : Fin 4 → ℕ) :
    Ideal.absNorm (∏ i, (above K (d i))^(e i)) =
      (64 ^ Module.finrank B K) ^ (∑ i, e i) := by
  rw [map_prod,← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow,above,Ideal.absNorm_algebraMap,
    ← IsFractionRing.finrank_eq (𝓞 B) B (𝓞 K) K]
  exact congrArg (fun m : ℕ => (m ^ Module.finrank B K)^e i) (hn i)

theorem bound (hd : Module.finrank ℚ B = 24)
    (hB : (discr B).natAbs ≤ baseDisc)
    (d : Fin 4 → Debit.Prime B) (hn : ∀ i, Debit.norm (d i) = 64)
    (h : differentIdeal (𝓞 B) (𝓞 K) ^ denominator ∣ ∏ i, above K (d i) ^ exponents i) :
    log (rootDiscriminant K) ≤ Analytic.Six.ℓ := by
  have ht := map_dvd Ideal.absNorm h
  rw [map_pow,upper_norm d hn] at ht
  have hle := Nat.le_of_dvd (by positivity) ht
  have hm : (Ideal.absNorm (differentIdeal (𝓞 B) (𝓞 K)) : ℝ) ^ denominator ≤
      ((64:ℝ) ^ Module.finrank B K) ^ (∑ i, exponents i) := by exact_mod_cast hle
  have hp : (0:ℝ) < Ideal.absNorm (differentIdeal (𝓞 B) (𝓞 K)) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr differentIdeal_ne_bot))
  have hl := log_le_log (pow_pos hp denominator) hm
  rw [log_pow,log_pow,log_pow,show (64:ℝ)=2^6 by norm_num,log_pow,Nat.cast_sum] at hl
  have hbase : absoluteDiscriminant B ≤ (44642894021286606693236521:ℝ) := by
    unfold absoluteDiscriminant
    unfold baseDisc at hB
    exact_mod_cast hB
  rw [tower (B:=B),rootDiscriminant,log_rpow (absoluteDiscriminant_pos B),←
    Module.finrank_mul_finrank ℚ B K,hd,Nat.cast_mul,Analytic.Six.ℓ,← sum_exponents]
  push_cast
  refine add_le_add ?_ ?_
  · linarith only [log_le_log (absoluteDiscriminant_pos B) hbase]
  · have hd' : (0:ℝ) < denominator := by norm_num [denominator]
    have he : (0:ℝ) < Module.finrank B K := Nat.cast_pos.mpr Module.finrank_pos
    push_cast at hl
    field_simp
    linarith only [hl]

end
end UnitDistance.BinaryTower.ProfileSix.Ramification
