module

public import UnitDistance.MixedTower.Base.SmallIdeals

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-!
# Vanishing of the S-class group

Each nonzero integral ideal becomes principal upon multiplication by
an ideal supported on S. The proof takes a norm-bounded representative
of the ideal class, then applies the explicit prime witnesses.
-/

noncomputable section
open NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors
namespace UnitDistance.MixedTower.Base
variable {B : Type} [Field B] [NumberField B]

theorem Principalizable.mul {I J : Ideal (𝓞 B)} (hI : Principalizable I)
    (hJ : Principalizable J) : Principalizable (I * J) := by
  obtain ⟨a,A,k,ha,hA,eA⟩ := hI
  obtain ⟨b,C,l,hb,hC,eC⟩ := hJ
  refine ⟨a*b,A*C,k+l,mul_ne_zero ha hb,?_,?_⟩
  · rw [pow_add]; exact Ideal.mul_mem_mul hA hC
  · rw [mul_mul_mul_comm,eA,eC,Ideal.span_singleton_mul_span_singleton]

theorem Principalizable.prod (s : Multiset (Ideal (𝓞 B)))
    (h : ∀ I ∈ s, Principalizable I) : Principalizable s.prod := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.prod_zero]
    apply Principalizable.of_mem
    rw [Ideal.one_eq_top]
    exact Submodule.mem_top
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact (h _ (Multiset.mem_cons_self _ _)).mul (ih fun I hI =>
      h _ (Multiset.mem_cons_of_mem hI))

theorem Principalizable.of_class {I J : (Ideal (𝓞 B))⁰}
    (h : ClassGroup.mk0 I = ClassGroup.mk0 J) (hJ : Principalizable J.val) :
    Principalizable I.val := by
  obtain ⟨a,A,k,ha,hA,eA⟩ := hJ
  have h0 : A ≠ 0 := by
    intro e
    rw [e,mul_zero,Ideal.zero_eq_bot,eq_comm,Ideal.span_singleton_eq_bot] at eA
    exact ha eA
  let A' : (Ideal (𝓞 B))⁰ := ⟨A,mem_nonZeroDivisors_iff_ne_zero.mpr h0⟩
  have he : ClassGroup.mk0 J = (ClassGroup.mk0 A')⁻¹ :=
    ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨a,ha,eA⟩
  obtain ⟨b,hb,eb⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp (h.trans he)
  exact ⟨b,A,k,hb,hA,eb⟩

namespace Data
variable (D : Data B)
include D

theorem principalizable (I : Ideal (𝓞 B)) (hI : I ≠ ⊥) : Principalizable I := by
  let I' : (Ideal (𝓞 B))⁰ := ⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩
  obtain ⟨J,hJ,hN⟩ := exists_ideal_in_class_of_norm_le (ClassGroup.mk0 I')
  apply Principalizable.of_class hJ.symm
  have hJ0 : J.val ≠ ⊥ := nonZeroDivisors.coe_ne_zero J
  have hl : J.val.absNorm < 343 := by exact_mod_cast hN.trans_lt D.minkowski
  rw [← Ideal.prod_normalizedFactors_eq_self hJ0]
  refine Principalizable.prod _ (fun P hP => ?_)
  obtain ⟨hp,hle⟩ := (Ideal.mem_normalizedFactors_iff hJ0).mp hP
  have hP0 : P ≠ ⊥ := fun e => hJ0 (bot_unique (e ▸ hle))
  apply D.small_prime P hP0
  exact lt_of_le_of_lt (Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors J)
    (Ideal.absNorm_dvd_absNorm_of_le hle)) hl

theorem principalize (I : Ideal (𝓞 B)) (hI : I ≠ ⊥) :
    ∃ (a : 𝓞 B) (J : Ideal (𝓞 B)) (k : ℕ),
      a ≠ 0 ∧ (30 : 𝓞 B)^k ∈ J ∧ I * J = Ideal.span {a} :=
  D.principalizable I hI

end Data
end UnitDistance.MixedTower.Base
