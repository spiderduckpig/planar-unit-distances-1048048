-- Adapted from UnitDistance.Octic.Arithmetic.Trace.
module

public import UnitDistance.MixedTower.Layers.Bound

public import Mathlib.FieldTheory.Finiteness

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
open NumberField IsDedekindDomain UnitDistance.NumberFieldAnalysis
open scoped Classical
namespace UnitDistance.MixedTower.Layers

variable {B K : Type} [Field B] [NumberField B] [Field K] [NumberField K] [Algebra B K]

/- Relative trace test at a prime of odd norm, with ef = 4. -/
attribute [local instance] Ideal.Quotient.field in
theorem trace_test (P : Ideal (𝓞 B)) [P.IsMaximal]
    (hP : P.absNorm = 5 ∨ P.absNorm = 9)
    (I J : Ideal (𝓞 K)) (hcop : IsCoprime I J)
    (hprod : I * J = Ideal.map (algebraMap (𝓞 B) (𝓞 K)) P)
    (hnorm : Ideal.absNorm I = P.absNorm ^ 4) :
    ¬ I ∣ differentIdeal (𝓞 B) (𝓞 K) := by
  have h₁ : 1 < P.absNorm := by omega
  have hn : (4 : 𝓞 B) ∉ P := by
    intro h
    have h₂ : (2 : 𝓞 B) ∈ P := by
      rw [show (4 : 𝓞 B) = 2 * 2 by norm_num] at h
      exact (Ideal.IsPrime.mul_mem_iff_mem_or_mem (inferInstance : P.IsPrime)).mp h |>.elim id id
    have h₃ := Ideal.absNorm_mem P
    rcases hP with hP|hP
    · rw [hP] at h₃
      have h₄ := P.sub_mem h₃ (P.mul_mem_left 2 h₂)
      norm_num at h₄
      apply P.one_notMem
      convert h₄ using 1
    · rw [hP] at h₃
      have h₄ := P.sub_mem h₃ (P.mul_mem_left 4 h₂)
      norm_num at h₄
      apply P.one_notMem
      convert h₄ using 1
  let F := (𝓞 B) ⧸ P
  let : Algebra F (𝓞 K ⧸ I) := Ideal.Quotient.algebraQuotientOfLEComap (by
    rw [← Ideal.map_le_iff_le_comap,← hprod]
    exact Ideal.mul_le_left)
  let : Algebra F (𝓞 K ⧸ J) := Ideal.Quotient.algebraQuotientOfLEComap (by
    rw [← Ideal.map_le_iff_le_comap,← hprod]
    exact Ideal.mul_le_right)
  have : IsScalarTower (𝓞 B) F (𝓞 K ⧸ I) := .of_algebraMap_eq' rfl
  have : IsScalarTower (𝓞 B) F (𝓞 K ⧸ J) := .of_algebraMap_eq' rfl
  have : Module.Finite F (𝓞 K ⧸ I) :=
    Module.Finite.of_restrictScalars_finite (𝓞 B) F _
  have : Module.Finite F (𝓞 K ⧸ J) :=
    Module.Finite.of_restrictScalars_finite (𝓞 B) F _
  have hF : Nat.card F = P.absNorm := rfl
  have hd : Module.finrank F (𝓞 K ⧸ I) = 4 := by
    change Nat.card (𝓞 K ⧸ I) = _ at hnorm
    rw [Module.natCard_eq_pow_finrank (K := F),hF] at hnorm
    exact Nat.pow_right_injective h₁ hnorm
  let e : (𝓞 K ⧸ P.map (algebraMap (𝓞 B) (𝓞 K))) ≃ₐ[F] ((𝓞 K ⧸ I) × (𝓞 K ⧸ J)) :=
    { __ := (Ideal.quotEquivOfEq hprod.symm).trans (Ideal.quotientMulEquivQuotientProd I J hcop)
      commutes' := Quotient.ind fun _ ↦ rfl }
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (e.symm (1,0))
  refine not_dvd_differentIdeal_of_intTrace_not_mem (𝓞 B) I J hprod a ?_ ?_
  · have he := congr((e $ha).2)
    simp at he
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    exact he
  · rw [← Ideal.Quotient.eq_zero_iff_mem,← Algebra.trace_quotient_eq_of_isDedekindDomain,
      ha,Algebra.trace_eq_of_algEquiv,Algebra.trace_prod_apply]
    have ht := Algebra.trace_algebraMap (R := F) (S := 𝓞 K ⧸ I) 1
    rw [map_one,hd,nsmul_eq_mul,mul_one] at ht
    simp only [map_zero,add_zero]
    intro h
    apply hn
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_ofNat]
    exact ht.symm.trans h

theorem tame_bound (s : Splitting B K) : TameBound B K := by
  intro v hv W
  let P := v.asIdeal
  let Q := W.1.asIdeal
  have : P.IsMaximal := v.isPrime.isMaximal v.ne_bot
  have : Q.IsMaximal := W.1.isPrime.isMaximal W.1.ne_bot
  have : Q.LiesOver P := primeFiber_liesOver B K v W
  have hne : P.map (algebraMap (𝓞 B) (𝓞 K)) ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)).not.mpr
      v.ne_bot
  obtain ⟨J,hcop,hprod⟩ := Ideal.eq_prime_pow_mul_coprime hne Q
  have he : Q.ramificationIdx (𝓞 B) = 2 := (s.tame v hv W).1
  rw [← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count _ _ hne,he] at hprod
  apply trace_test P hv (Q^2) J (Ideal.isCoprime_iff_sup_eq.mpr hcop).pow_left hprod.symm
  change Ideal.absNorm (W.1.asIdeal ^ 2) = _
  rw [map_pow,norm_fiber W,(s.tame v hv W).2,← pow_mul]

end UnitDistance.MixedTower.Layers
