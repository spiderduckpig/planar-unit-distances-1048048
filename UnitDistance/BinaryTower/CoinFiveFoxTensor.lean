module

public import UnitDistance.BinaryTower.CoinFiveTruncate

@[expose] public section

/-! Scalar extension of a derivative. An inclusion on kernels
extends by factoring through the quotient of the target module. -/
namespace UnitDistance.BinaryTower.Presentation.CoinFox
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

open GroupAugmentation
open DirectGrowth.ExtendField (Vec rows)
open DirectCode (Fox)
variable {M V I : Type} [Field M] [Algebra k M] [Group V]
open Cycling (Ext expand coeR expand_single)
open scoped TensorProduct
variable {R S : Type} [Ring R] [Algebra k R] [Ring S] [Algebra k S]
  {E : Type} [AddCommGroup E] [Module M E] [Module k E] [IsScalarTower k M E]

def extend (M : Type) [Field M] [Algebra k M] [Module M E] [IsScalarTower k M E]
    (f : R →ₗ[k] E) : Ext M R →ₗ[M] E :=
  TensorProduct.AlgebraTensorModule.lift (LinearMap.toSpanSingleton M _ f)

theorem extend_coe (f : R →ₗ[k] E) (x : R) :
    extend M f (coeR M R x) = f x := by
  change (1:M) • f x = _
  exact one_smul _ _

theorem extend_kernel (q : R →ₐ[k] S) (hq : Function.Surjective q)
    (f : R →ₗ[k] E) (T : Submodule M E) (hf : ∀ z, q z = 0 → f z ∈ T)
    (x : Ext M R) (hx : expand M q x = 0) : extend M f x ∈ T := by
  obtain ⟨g,hg⟩ := factor q.toLinearMap hq ((T.mkQ.restrictScalars k).comp f)
    (fun z hz => (Submodule.Quotient.mk_eq_zero _).mpr (hf z hz))
  have eq (y : Ext M R) : T.mkQ (extend M f y) = extend M g (expand M q y) := by
    induction y using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
    | tmul c a =>
      rw [Cycling.single,map_smul,map_smul,map_smul,expand_single,map_smul,extend_coe,extend_coe]
      exact congrArg (c • ·) (hg a).symm
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change T.mkQ (extend M f x) = 0
  rw [eq,hx,map_zero]

theorem extend_mul (ev : Ext M R →ₐ[M] A M V) (f : R →ₗ[k] Vec M V)
    (hf : ∀ a b, f (a*b) = ev (coeR M R a) • f b +
      augmentation M V (ev (coeR M R b)) • f a)
    (x y : Ext M R) :
    extend M f (x*y) = ev x • extend M f y +
      augmentation M V (ev y) • extend M f x := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [add_mul,map_add,ha,hb,map_add,map_add,add_smul,smul_add,add_add_add_comm]
  | tmul c a =>
    induction y using TensorProduct.inductionOn with
    | add b d hb hd =>
      rw [mul_add,map_add,hb,hd,map_add,map_add,map_add,smul_add,add_smul,add_add_add_comm]
    | tmul d b =>
      rw [Cycling.single c a,Cycling.single d b,smul_mul_assoc,mul_smul_comm,← map_mul,
        map_smul,map_smul,extend_coe,hf,map_smul,map_smul,map_smul,map_smul,map_smul,
        extend_coe,extend_coe,smul_add,smul_add,smul_assoc c (ev _),smul_comm d (ev _),
        smul_eq_mul,mul_smul,smul_comm c d,smul_comm c (augmentation _ _ _)]

end
end UnitDistance.BinaryTower.Presentation.CoinFox
