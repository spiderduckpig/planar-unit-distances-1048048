module

public import UnitDistance.BinaryTower.StripStableCompletion

/-! The embedding of the global closure into each local closure may be
chosen independently. One global conjugator corrects both choices on
the entire image of the local Galois group.
Adapted from MixedTower.Base.Conjugation.Transport. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 460000

noncomputable section
open NumberField IsDedekindDomain
open scoped Classical NumberField
namespace UnitDistance.BinaryTower.ProfileDirect.MarkStage
open Direct (A B)
open DirectRelations (Support)
open DirectRelations.Eleven (Γ Omega)

namespace Transport

theorem compare {K E L : Type} [Field K] [Field E] [Field L] [Algebra K E]
    [Normal K E] (f g : E →+* L)
    (h : ∀ x : K, f (algebraMap K E x) = g (algebraMap K E x)) :
    ∃ γ : Gal(E/K), ∀ x : E, f (γ x) = g x := by
  let : Algebra K L := (f.comp (algebraMap K E)).toAlgebra
  let : Algebra E L := f.toAlgebra
  have : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq' rfl
  let g' : E →ₐ[K] L := { g with commutes' := fun r => (h r).symm }
  exact ⟨AlgHom.restrictNormal' g' E,fun x => AlgHom.restrictNormal_commutes g' E x⟩


variable (v w : Prime) (hw : mate v = w)

def aut (g : Abs v) : Abs w where
  toRingEquiv := ((localClosureJ v w hw).symm.trans g.toRingEquiv).trans (localClosureJ v w hw)
  commutes' x := by
    obtain ⟨y,rfl⟩ := (localJ v w hw).surjective x
    change localClosureJ v w hw (g ((localClosureJ v w hw).symm _)) = _
    rw [← localClosureJ_base,RingEquiv.symm_apply_apply,AlgEquiv.commutes]

theorem aut_apply (g : Abs v) (x : AlgebraicClosure (complete v)) :
    aut v w hw g (localClosureJ v w hw x) = localClosureJ v w hw (g x) := by
  change localClosureJ v w hw (g ((localClosureJ v w hw).symm _)) = _
  rw [RingEquiv.symm_apply_apply]

variable (C : Lift)

theorem exists_adjust :
    ∃ γ : Γ, ∀ x : Omega,
      localClosureJ v w hw (embed v x) = embed w (γ⁻¹ (C.J x)) := by
  let f := (embed w).comp Omega.val.toRingHom
  let g := (localClosureJ v w hw).toRingHom.comp
    ((embed v).comp (Omega.val.toRingHom.comp C.J.toRingHom))
  have h (x : B) : f (algebraMap B _ x) = g (algebraMap B _ x) := by
    change embed w (algebraMap B (AlgebraicClosure B) x) =
      localClosureJ v w hw (embed v (C.J (algebraMap B Omega x)))
    rw [C.base]
    change embed w (algebraMap B (AlgebraicClosure B) x) =
      localClosureJ v w hw (embed v (algebraMap B (AlgebraicClosure B) (Direct.j x)))
    unfold embed
    rw [MixedTower.Interface.embed_base w,MixedTower.Interface.embed_base v,localClosureJ_base,
      localJ_base]
    exact congrArg (fun z => algebraMap (complete w) (AlgebraicClosure (complete w))
      (algebraMap B _ z)) (DFunLike.congr_fun Direct.j_mul_j x).symm
  have hx := compare (K:=B) (E:=Omega) (L:=AlgebraicClosure (complete w)) f g
  have h' : ∃ γ : Γ, ∀ x : Omega, f (γ x) = g x := by
    apply hx
    exact h
  obtain ⟨γ,hγ⟩ := h'
  refine ⟨γ⁻¹,fun x => ?_⟩
  rw [inv_inv]
  have ha := hγ (C.J x)
  change embed w (γ (C.J x)) =
    localClosureJ v w hw (embed v (C.J (C.J x))) at ha
  rw [C.square] at ha
  exact ha.symm

theorem conjugate (g : Abs v) :
    IsConj (localMap w (aut v w hw g)) (C.action (localMap v g)) := by
  obtain ⟨γ,hγ⟩ := exists_adjust v w hw C
  apply isConj_iff.mpr
  refine ⟨γ,?_⟩
  apply AlgEquiv.ext
  intro x
  obtain ⟨y,rfl⟩ := C.J.surjective x
  change (γ * localMap w (aut v w hw g) * γ⁻¹) (C.J y) =
    C.J (localMap v g (C.J (C.J y)))
  rw [C.square,AlgEquiv.mul_apply,AlgEquiv.mul_apply]
  apply γ.symm.injective
  rw [AlgEquiv.symm_apply_apply]
  apply Subtype.ext
  apply (embed w).injective
  change embed w (localMap w (aut v w hw g) (γ⁻¹ (C.J y))) =
    embed w (γ⁻¹ (C.J _))
  rw [← hγ,← local_action w (aut v w hw g),← hγ,aut_apply,local_action]

end Transport

end UnitDistance.BinaryTower.ProfileDirect.MarkStage
