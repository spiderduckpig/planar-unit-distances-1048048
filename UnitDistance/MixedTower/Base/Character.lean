module

public import UnitDistance.MixedTower.Base.Elementary

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-!
# Kummer characters on the maximal pro-two group
-/

noncomputable section
open NumberField UnitDistance.MixedTower.Sieve UnitDistance.Sqrt241.ProP
open UnitDistance.Multiquadratic
namespace UnitDistance.MixedTower.Base.Data

variable {B : Type} [Field B] [NumberField B] (D : Data B)

def χ : Γ B →ₜ* V where
  toMonoidHom := (rootSignHom D.d D.rootE D.rootE_sq D.rootE_ne).comp
    (AlgEquiv.restrictNormalHom D.elementary)
  continuous_toFun := (continuous_of_discreteTopology (f :=
    rootSignHom D.d D.rootE D.rootE_sq D.rootE_ne)).comp
      (InfiniteGalois.restrictNormalHom_continuous D.elementary)

theorem χ_surjective : Function.Surjective D.χ :=
  (rootSignHom_surjective D.d D.rootE D.rootE_sq D.rootE_ne D.independent_vector).comp
    (AlgEquiv.restrictNormalHom_surjective (Omega B))

theorem χ_action (g : Γ B) (k : Fin 11) :
    g (D.root k) = binarySign ((D.χ g).toAdd k) * D.root k := by
  have h := rootCharacter_action D.d D.rootE D.rootE_sq
    (AlgEquiv.restrictNormalHom D.elementary g) k
  have e := congrArg D.elementary.val h
  rw [map_mul,binarySign,map_intCast,← binarySign] at e
  exact (AlgEquiv.restrictNormalHom_apply D.elementary g (D.rootE k)).symm.trans e

theorem χ_zero_iff (g : Γ B) (k : Fin 11) :
    (D.χ g).toAdd k = 0 ↔ g (D.root k) = D.root k := by
  rw [D.χ_action]
  have h0 : (binarySign 0 : Omega B) = 1 := by simp [binarySign,binarySignInteger]
  constructor
  · intro h
    rw [h,h0,one_mul]
  · intro h
    apply binarySign_injective (E := Omega B)
    apply mul_right_cancel₀ (D.root_ne k)
    rw [h,h0,one_mul]

theorem χ_absolute_zero_iff (σ : Gal(AlgebraicClosure B/B)) (k : Fin 11)
    (x : AlgebraicClosure B) (hx : x^2 = algebraMap B _ (rad k D.i D.r D.u D.v)) :
    (D.χ (absoluteToMaximalProPOutside B 2 (S B) σ)).toAdd k = 0 ↔ σ x = x := by
  rw [D.χ_zero_iff,← (Omega B).val.injective.eq_iff]
  have he : ∀ y : Omega B, (Omega B).val.toRingHom (absoluteToMaximalProPOutside B 2 (S B) σ y) = σ y :=
    absoluteToMaximalProPOutside_apply B 2 (S B) σ
  rw [he]
  change σ (D.root k : AlgebraicClosure B) = (D.root k : AlgebraicClosure B) ↔ _
  have hs : x^2 = (D.root k : AlgebraicClosure B)^2 :=
    hx.trans (UnitDistance.Sqrt241.Relation.sqrtRoot_sq _).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
  · rw [h]
  · rw [h,map_neg,neg_inj]

theorem χ_fixing : D.χ.toMonoidHom.ker = D.elementary.fixingSubgroup := by
  ext g
  rw [MonoidHom.mem_ker,D.fixes_iff]
  change D.χ g = 1 ↔ _
  rw [← Multiplicative.toAdd.injective.eq_iff,funext_iff]
  exact forall_congr' (D.χ_zero_iff g)

theorem elementary_degree : Module.finrank B D.elementary = 2048 := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index,← D.χ_fixing,
    Subgroup.index_ker,MonoidHom.range_eq_top.mpr D.χ_surjective,
    Nat.card_congr Subgroup.topEquiv.toEquiv,Nat.card_congr Multiplicative.toAdd]
  simp [Nat.card_eq_fintype_card,ZMod.card]

end UnitDistance.MixedTower.Base.Data
