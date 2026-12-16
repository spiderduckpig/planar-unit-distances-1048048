module

public import UnitDistance.MixedTower.Layers.Bound
public import UnitDistance.MixedTower.Witness

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
open NumberField IsDedekindDomain UnitDistance.NumberFieldAnalysis
open scoped Classical
namespace UnitDistance.MixedTower.Layers

variable {B K : Type} [Field B] [NumberField B] [Field K] [NumberField K] [Algebra B K]

open Real
attribute [local instance] normFintype

theorem norm_nonzero {I : Ideal (𝓞 K)} (h : I ≠ ⊥) : (I.absNorm : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr h)

theorem block_log {v : Place B} {d e f : ℕ} (he : 0 < e) (hf : 0 < f)
    (ht : ∀ P : PrimeFiber B K v, P.1.asIdeal.ramificationIdx (𝓞 B) = e ∧
      P.1.asIdeal.inertiaDeg (𝓞 B) = f) :
    log (Ideal.absNorm (block K v d) : ℝ) =
      (Module.finrank B K : ℝ) * (d / (e : ℝ)) * log (v.asIdeal.absNorm : ℝ) := by
  have card := primeFiber_card_mul_of_uniform B K v e f ht
  have norm (P : PrimeFiber B K v) : Ideal.absNorm (P.1.asIdeal ^ d) =
      (v.asIdeal.absNorm ^ f) ^ d := by rw [map_pow,norm_fiber P,(ht P).2]
  rw [block,map_prod]
  simp_rw [norm]
  rw [Finset.prod_const,Finset.card_univ,← card]
  push_cast
  rw [Real.log_pow,Real.log_pow,Real.log_pow]
  have he' : (e : ℝ) ≠ 0 := by positivity
  field_simp
  <;> ring

theorem overNorm_log (s : Splitting B K) (q : ℕ) (hq : q = 5 ∨ q = 9) :
    log (Ideal.absNorm (overNorm B K q) : ℝ) =
      (primeNormCount B q : ℝ) * ((Module.finrank B K : ℝ) * (1/2) * log (q : ℝ)) := by
  rw [overNorm,map_prod,Nat.cast_prod,Real.log_prod (fun _ _ => norm_nonzero block_ne)]
  have hw (x : PrimeNormFiber B q) :
      log (Ideal.absNorm (block K x.1 1) : ℝ) =
      (Module.finrank B K : ℝ) * (1/2) * log (q : ℝ) := by
    rw [block_log (e := 2) (f := 2) (by decide) (by decide)
      (s.tame x.1 (x.2.symm ▸ hq)),x.2,Nat.cast_one,Nat.cast_ofNat]
  simp_rw [hw]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,primeNormCount,Nat.card_eq_fintype_card]

theorem charge_log (D : Base.Data B) (s : Splitting B K) :
    log (Ideal.absNorm (charge s) : ℝ) = (Module.finrank B K : ℝ) *
      (log 15 + 4431/256 * log 2) := by
  have dy (i : Fin 4) : log (Ideal.absNorm (block K (s.dy i) (d₂ i)) : ℝ) =
      (Module.finrank B K : ℝ) * (d₂ i / (e₂ i : ℝ)) * log 2 := by
    have he : 0 < e₂ i := by unfold e₂; split <;> decide
    rw [block_log he (by decide) (s.two i),s.norm,Nat.cast_ofNat]
  have hm : (∏ i, block K (s.dy i) (d₂ i)) ≠ ⊥ :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => block_ne
  rw [charge,map_mul,map_mul,Nat.cast_mul,Nat.cast_mul,
    log_mul (mul_ne_zero (norm_nonzero hm) (norm_nonzero overNorm_ne)) (norm_nonzero overNorm_ne),
    log_mul (norm_nonzero hm) (norm_nonzero overNorm_ne),map_prod,Nat.cast_prod,
    Real.log_prod (fun _ _ => norm_nonzero block_ne),
    overNorm_log s 5 (.inl rfl),overNorm_log s 9 (.inr rfl),D.count_five,D.count_nine]
  simp_rw [dy]
  rw [Fin.sum_univ_four]
  norm_num [e₂,d₂,Groups.quaternion]
  rw [show (15 : ℝ) = 3*5 by norm_num,log_mul (by norm_num) (by norm_num),
    show (9 : ℝ) = 3^2 by norm_num,Real.log_pow]
  norm_num
  <;> ring

theorem log_rd (D : Base.Data B) (s : Splitting B K) (ht : TameBound B K) (hd : DyadicBound s) :
    log (rootDiscriminant K) ≤ Witness.ambientLog := by
  have hpos : 0 < (Module.finrank B K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hdiff : differentIdeal (𝓞 B) (𝓞 K) ≠ ⊥ := differentIdeal_ne_bot
  have hle : log (Ideal.absNorm (differentIdeal (𝓞 B) (𝓞 K)) : ℝ) ≤
      log (Ideal.absNorm (charge s) : ℝ) := by
    refine log_le_log (lt_of_le_of_ne (Nat.cast_nonneg _) (norm_nonzero hdiff).symm) ?_
    exact Nat.cast_le.mpr (Nat.le_of_dvd
      (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (charge_ne s)))
      (map_dvd Ideal.absNorm (different_dvd D s ht hd)))
  rw [charge_log D s] at hle
  rw [rootDiscriminant,log_rpow (absoluteDiscriminant_pos _),absoluteDiscriminant,
    natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow B (𝓞 B) K (𝓞 K),D.abs_discr,
    ← Module.finrank_mul_finrank ℚ B K,D.degree,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,
    log_mul (norm_nonzero hdiff) (by positivity),Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add hle le_rfl) (by positivity))
  unfold Witness.ambientLog
  field_simp
  <;> ring_nf
  <;> exact le_rfl

end UnitDistance.MixedTower.Layers
