module

public import UnitDistance.BinaryTower.MarkStageField

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

/-! Conjugation descends to a finite stage whenever it preserves the
kernel of the quotient. Compare MixedTower.Base.Conjugation.Signature. -/

noncomputable section
open NumberField IsDedekindDomain
open scoped Classical NumberField
namespace UnitDistance.BinaryTower.ProfileDirect.MarkStage
open Direct (B)
open DirectRelations (Support d)
open DirectRelations.Eleven (Γ Omega χ)

structure Lift where
  J : Omega ≃+* Omega
  square : ∀ x, J (J x) = x
  base : ∀ x : B, J (algebraMap B Omega x) = algebraMap B Omega (Direct.j x)

namespace Lift

variable (C : Lift)

def act (g : Γ) : Γ where
  toRingEquiv := (C.J.trans g.toRingEquiv).trans C.J
  commutes' x := by
    change C.J (g (C.J (algebraMap B Omega x))) = _
    rw [C.base,AlgEquiv.commutes,C.base]
    exact congrArg (algebraMap B Omega) (DFunLike.congr_fun Direct.j_mul_j x)

theorem act_apply (g : Γ) (x : Omega) : C.act g x = C.J (g (C.J x)) := rfl

theorem act_sq (g : Γ) : C.act (C.act g) = g := by
  ext x
  rw [act_apply,act_apply,square,square]

def σ : Γ ≃* Γ where
  toFun := C.act
  invFun := C.act
  left_inv := C.act_sq
  right_inv := C.act_sq
  map_mul' g h := by
    apply AlgEquiv.ext
    intro x
    change C.J (g (h (C.J x))) = C.J (g (C.J (C.J (h (C.J x)))))
    rw [square]

variable (U : OpenNormalSubgroup Γ) (hs : ∀ g ∈ U, C.σ g ∈ U)

include hs in
theorem mem {x : Omega} (hx : x ∈ field U) : C.J x ∈ field U := by
  rw [field,IntermediateField.mem_fixedField_iff] at hx ⊢
  intro g hg
  have h : C.J (g (C.J x)) = x := hx (C.σ g) (hs g hg)
  exact (C.square _).symm.trans (congrArg C.J h)

attribute [local instance] finite galois number

def descend : field U ≃+* field U where
  toFun x := ⟨C.J x,C.mem U hs x.property⟩
  invFun x := ⟨C.J x,C.mem U hs x.property⟩
  left_inv x := Subtype.ext (C.square x)
  right_inv x := Subtype.ext (C.square x)
  map_mul' x y := Subtype.ext (map_mul C.J (x:Omega) y)
  map_add' x y := Subtype.ext (map_add C.J (x:Omega) y)

include hs in
theorem stable : ∃ τ : Gal(field U/ℚ), ∀ x : B,
    τ (algebraMap B (field U) x) = algebraMap B (field U) (Direct.j x) :=
  ⟨(C.descend U hs).toRatAlgEquiv,fun x => Subtype.ext (C.base x)⟩

end Lift

end UnitDistance.BinaryTower.ProfileDirect.MarkStage
