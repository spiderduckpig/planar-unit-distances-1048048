module

public import UnitDistance.MixedTower.Relations.Drop
import Mathlib.Tactic.Ring

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 2300000

/-!
# Norms from a quadratic algebra after arbitrary scalar extension
-/

noncomputable section
open CategoryTheory NumberField IsDedekindDomain
open scoped NumberField TensorProduct
open UnitDistance.ArithmeticProP ClassFieldTower.Cohomology

namespace UnitDistance.MixedTower.Relations

variable (K F : Type) [Field K] [Field F] [Algebra K F]

structure Root (π : K) (r : F) : Prop where
  ns : ¬IsSquare π
  sq : r ^ 2 = algebraMap K F π
  span : ∀ z : F, ∃ a b : K, z = algebraMap K F a + algebraMap K F b * r

variable {K F}

private theorem tmul_base {A : Type} [Field A] [Algebra K A] (a : A) (b : K) (z : F) :
    a ⊗ₜ[K] (algebraMap K F b * z) = (algebraMap K A b * a) ⊗ₜ[K] z := by
  rw [← Algebra.smul_def, ← Algebra.smul_def, TensorProduct.smul_tmul]

theorem Root.tensor {π : K} {r : F} (h : Root K F π r)
    {A : Type} [Field A] [Algebra K A] (z : A ⊗[K] F) :
    ∃ x y : A, z = x ⊗ₜ[K] (1 : F) + y ⊗ₜ[K] r := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0,0,by simp⟩
  | tmul a z =>
    obtain ⟨b,c,hz⟩ := h.span z
    refine ⟨algebraMap K A b * a,algebraMap K A c * a,?_⟩
    rw [hz,TensorProduct.tmul_add, tmul_base, ← tmul_base a b (1 : F), mul_one]
  | add x y hx hy =>
    obtain ⟨a,b,rfl⟩ := hx
    obtain ⟨c,d,rfl⟩ := hy
    exact ⟨a+c,b+d,by rw [TensorProduct.add_tmul, TensorProduct.add_tmul, add_add_add_comm]⟩

variable [FiniteDimensional K F] [IsGalois K F] [Infinite K]

theorem Root.tensor_norm {π : K} {r : F} (h : Root K F π r)
    (hd : Module.finrank K F = 2)
    {A : Type} [Field A] [Algebra K A] (z : A ⊗[K] F) :
    ∃ x y : A, Algebra.norm A z = x^2 - algebraMap K A π * y^2 := by
  classical
  have hne : ¬∀ σ : Gal(F/K), σ r = r := by
    intro hc
    obtain ⟨a,ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (E := F) r).mpr hc
    apply h.ns
    refine ⟨a,(algebraMap K F).injective ?_⟩
    rw [map_mul, ha, ← pow_two, h.sq]
  push Not at hne
  obtain ⟨σ,hσ⟩ := hne
  have hs : σ r = -r := by
    have he : σ r ^ 2 = r ^ 2 := by rw [← map_pow, h.sq, σ.commutes]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left hσ
  have hn : (1 : Gal(F/K)) ≠ σ := by rintro rfl; exact hσ rfl
  have hgal : (Finset.univ : Finset Gal(F/K)) = {1,σ} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hd, Finset.card_pair hn]
  obtain ⟨x,y,rfl⟩ := h.tensor z
  refine ⟨x,y,?_⟩
  apply Algebra.TensorProduct.includeLeft_injective
    (R := K) (S := K) (A := A) (B := F) (algebraMap K F).injective
  rw [RelativeIdeleGroup.includeLeft_norm_eq_prod_scalarConjugations, hgal,
    Finset.prod_pair hn]
  simp only [map_add, RelativeIdeleGroup.scalarConjugation_tmul, AlgEquiv.one_apply,
    map_one, hs, TensorProduct.tmul_neg, ← sub_eq_add_neg, ← sq_sub_sq, pow_two,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, show r * r = algebraMap K F π by
      rw [← pow_two, h.sq]]
  change (x * x) ⊗ₜ[K] (1 : F) - (y * y) ⊗ₜ[K] algebraMap K F π =
    (x * x - algebraMap K A π * (y * y)) ⊗ₜ[K] (1 : F)
  rw [TensorProduct.sub_tmul, ← tmul_base, mul_one]

end UnitDistance.MixedTower.Relations
