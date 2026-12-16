module

public import UnitDistance.MixedTower.Local.Artin
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Tactic.Ring

@[expose] public section
set_option maxHeartbeats 2000000

/-!
# Artin symbols on quadratic radicals

An explicit quadratic norm certificate suffices to prove a zero
in the elementary quotient. This formulation includes split radicals.
-/

noncomputable section
namespace UnitDistance.MixedTower.Relations
open scoped ValuativeRel
open LocalFieldTheory LocalClassFieldTheory Polynomial

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CharZero K]

theorem artin_fixes_of_norm {σ : Gal(AlgebraicClosure K/K)} {u : Kˣ}
    (hσ : Local.HasArtin K σ u) {d : K} {y : AlgebraicClosure K}
    (hy : y^2 = algebraMap K _ d)
    (a b : K) (hu : a^2 - d*b^2 = (u : K)) : σ y = y := by
  classical
  by_contra hm
  have hneg : σ y = -y := by
    have he : (σ y)^2 = y^2 := by rw [← map_pow,hy,σ.commutes]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left hm
  have hi : IsIntegral K y := by
    refine ⟨X^2 - C d,monic_X_pow_sub_C _ (by decide : (2:ℕ) ≠ 0),?_⟩
    rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,hy,sub_self]
  have hp : minpoly K y = X^2 - C d := by
    symm
    apply minpoly.eq_of_irreducible_of_monic
    · apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
      intro z hz
      rw [← hz,map_pow] at hy
      apply hm
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with he | he
      · rw [he,σ.commutes]
      · rw [he,map_neg,σ.commutes]
    · rw [map_sub,map_pow,aeval_X,aeval_C,hy,sub_self]
    · exact monic_X_pow_sub_C _ (by decide : (2:ℕ) ≠ 0)
  let E := IntermediateField.adjoin K {y}
  let : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional hi
  have hd : Module.finrank K E = 2 := by
    dsimp only [E]
    rw [IntermediateField.adjoin.finrank hi,hp,natDegree_X_pow_sub_C]
  let : Algebra.IsQuadraticExtension K E := { finrank_eq_two' := hd }
  let : IsGalois K E := Algebra.IsQuadraticExtension.isGalois K E
  let z : E := ⟨y, IntermediateField.mem_adjoin_simple_self K _⟩
  let g : Gal(E/K) := AlgEquiv.restrictNormalHom E σ
  have hz : g z = -z := by
    apply Subtype.ext
    exact (AlgEquiv.restrictNormalHom_apply E σ z).trans hneg
  have hg : g ≠ 1 := by
    intro he
    apply hm
    change σ (z : AlgebraicClosure K) = _
    rw [← AlgEquiv.restrictNormalHom_apply E σ z]
    change (g z : AlgebraicClosure K) = y
    rw [he]
    rfl
  have hcard : Nat.card Gal(E/K) = 2 := (IsGalois.card_aut_eq_finrank K E).trans hd
  have hgal : (Finset.univ : Finset Gal(E/K)) = {1,g} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,hcard,Finset.card_pair (Ne.symm hg)]
  have hsq : z^2 = algebraMap K E d := by
    apply Subtype.ext
    exact hy
  let w := algebraMap K E a + algebraMap K E b * z
  have hw : Algebra.norm K w = u := by
    apply (algebraMap K E).injective
    rw [Algebra.norm_eq_prod_automorphisms, hgal, Finset.prod_pair (Ne.symm hg)]
    dsimp only [w, AlgEquiv.one_apply]
    rw [map_add,map_mul,g.commutes,g.commutes,hz,mul_neg,← sub_eq_add_neg,← sq_sub_sq,
      mul_pow,hsq,← hu,map_sub,map_pow,map_mul,map_pow]
    ring
  have hw₀ : w ≠ 0 := fun he => u.ne_zero (by rw [← hw,he,Algebra.norm_zero])
  have hh : Abelianization.of g = 1 := by
    rw [show Abelianization.of g = _ from hσ E,← MonoidHom.mem_ker,localArtinMonoidHom_ker]
    refine ⟨Units.mk0 w hw₀,Units.ext ?_⟩
    rw [normUnits_apply_coe]
    exact hw
  let : IsCyclic Gal(E/K) := isCyclic_of_prime_card hcard
  let : IsMulCommutative Gal(E/K) := by infer_instance
  apply hg
  simpa only [Abelianization.lift_apply_of, MonoidHom.id_apply, map_one] using
    congrArg (Abelianization.lift (MonoidHom.id Gal(E/K))) hh

end UnitDistance.MixedTower.Relations
