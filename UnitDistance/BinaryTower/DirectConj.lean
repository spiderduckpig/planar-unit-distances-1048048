module

public import UnitDistance.BinaryTower.DirectQuadratic
public import UnitDistance.RelativeUnits

@[expose] public section

/-! The nontrivial automorphism, its norm formula and the integral generator. -/
namespace UnitDistance.BinaryTower.Direct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open NumberField Polynomial
noncomputable section

theorem conj_helper (A B : Type) [Field A] [Field B] [Algebra A B] [NumberField A]
    [NumberField B] [Algebra.IsQuadraticExtension A B] : ∃ σ : B ≃ₐ[A] B, σ ≠ 1 := by
  classical
  have _ : Nontrivial (B ≃ₐ[A] B) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,Algebra.IsQuadraticExtension.finrank_eq_two]
    decide)
  exact exists_ne 1

theorem exists_conj : ∃ σ : B ≃ₐ[A] B, σ ≠ 1 := conj_helper A B

def j : B ≃ₐ[A] B := exists_conj.choose

theorem j_ne : j ≠ 1 := exists_conj.choose_spec

theorem norm_product (x : B) : algebraMap A B (Algebra.norm A x) = x*j x :=
  RelativeUnits.norm_eq_mul_involution j j_ne x

theorem j_eta_ne : j eta ≠ eta := by
  intro h
  apply j_ne
  have he : j.toAlgHom = (1 : B ≃ₐ[A] B).toAlgHom := AdjoinRoot.algHom_ext h
  apply AlgEquiv.ext
  intro a
  have ha := DFunLike.congr_fun he a
  exact ha

private theorem other {F : Type} [Field F] {x y : F} (h : (x-y)*(x-(1-y))=0)
    (hne : x ≠ y) : x = 1-y := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne))

theorem j_eta : j eta = 1-eta := by
  have he := congrArg j eta_equation
  rw [map_add,map_sub,map_pow,j.commutes,map_zero] at he
  have h : (j eta - eta)*(j eta-(1-eta)) = 0 := by
    linear_combination he - eta_equation
  exact other h j_eta_ne

theorem j_mul_j : j*j = 1 := by
  have he : (j*j).toAlgHom = (1 : B ≃ₐ[A] B).toAlgHom := by
    apply AdjoinRoot.algHom_ext
    change j (j eta) = eta
    rw [j_eta,map_sub,map_one,j_eta,sub_sub_cancel]
  apply AlgEquiv.ext
  intro a
  have ha := DFunLike.congr_fun he a
  exact ha

theorem norm_shift (x : A) :
    Algebra.norm A (eta + algebraMap A B x) = x^2+x+m.ev theta := by
  apply (algebraMap A B).injective
  rw [norm_product,map_add,j_eta,j.commutes,map_add,map_add,map_pow]
  linear_combination -eta_equation

theorem eta_integral : IsIntegral (𝓞 A) eta := by
  refine ⟨quad (m.ev root),monic_quad _,?_⟩
  rw [← aeval_def]
  simp only [quad,map_add,map_sub,map_pow,aeval_X,aeval_C]
  rw [IsScalarTower.algebraMap_apply (𝓞 A) A B,V.map_ev]
  exact eta_equation

def integralEta : 𝓞 B := ⟨eta, isIntegral_trans eta eta_integral⟩

theorem eta_onO : integralEta^2-integralEta+algebraMap (𝓞 A) (𝓞 B) (m.ev root) = 0 := by
  apply IsFractionRing.injective (𝓞 B) B
  rw [map_zero,map_add,map_sub,map_pow,← IsScalarTower.algebraMap_apply,IsScalarTower.algebraMap_apply (𝓞 A) A B,
    V.map_ev]
  exact eta_equation

end

end UnitDistance.BinaryTower.Direct
