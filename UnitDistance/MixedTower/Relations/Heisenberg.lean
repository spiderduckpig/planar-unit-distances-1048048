module

public import UnitDistance.MixedTower.Relations.Tests
public import UnitDistance.MixedTower.Relations.Simultaneous
public import UnitDistance.Sqrt241.Presentation.Generic
public import UnitDistance.MixedTower.Groups.Quotient

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

/-!
# Six central extensions of the elementary group

Each law is the pullback of the triangular group of order eight
along the pair of tests assigned to a place. The centre coordinate
of every element of the global kernel is an invariant character.
-/

noncomputable section
namespace UnitDistance.MixedTower.Relations
open ProCGroups ProCGroups.ProC Groups GroupAugmentation ClassTwo

def law (i : Place) : V →ₗ[F] V →ₗ[F] F := (left i).smulRight (right i)

abbrev H (i : Place) := ClassTwo.GroupModel (R := ZMod 2) (V := Fin 11 → ZMod 2) (W := ZMod 2) (law i)

instance (i : Place) : TopologicalSpace (H i) := ⊥
instance (i : Place) : DiscreteTopology (H i) := ⟨rfl⟩

theorem law_apply (i : Place) (v w : V) : law i v w = left i v * right i w := rfl

theorem H_two (i : Place) : IsPGroup 2 (H i) := by
  apply IsPGroup.of_card (n := 12)
  rw [Nat.card_congr (GroupModel.equivProd (law i)),Nat.card_prod,Nat.card_fun]
  simp [F,Letters]

theorem finite_basis {P : Type} [Group P] [TopologicalSpace P] [DiscreteTopology P]
    [Finite P] (hp : IsPGroup 2 P) : HasPGroupOpenNormalBasis 2 P := by
  apply HasOpenNormalBasisInClass.of_allOpenNormalQuotients
  intro U
  exact ⟨inferInstance,hp.of_surjective (QuotientGroup.mk' U.toSubgroup)
    (QuotientGroup.mk'_surjective U.toSubgroup)⟩

def proj (i : Place) : H i →ₜ* Multiplicative V :=
  ⟨GroupModel.baseHom (law i),continuous_of_discreteTopology⟩

theorem proj_apply (i : Place) (h : H i) : (proj i h).toAdd = h.base := rfl

theorem elem_two : IsPGroup 2 (Multiplicative V) := by
  apply IsPGroup.of_card (n := 11)
  change Nat.card (Fin 11 → ZMod 2) = 2 ^ 11
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]

variable (v : Source →ₜ* Multiplicative V)

def rep (i : Place) : Source →ₜ* H i :=
  (FiniteFreeProTwo.isFree 11).liftHom (finite_basis (H_two i))
    (fun k => ⟨(v (sourceGen k)).toAdd,0⟩) continuous_of_discreteTopology

theorem rep_base (i : Place) (s : Source) : (rep v i s).base = (v s).toAdd := by
  have he : ((proj i).comp (rep v i)).toMonoidHom = v.toMonoidHom := by
    apply (FiniteFreeProTwo.isFree 11).hom_ext (finite_basis elem_two)
      ((proj i).comp (rep v i)).continuous v.continuous
    intro k
    change proj i (rep v i (sourceGen k)) = _
    unfold rep
    rw [(FiniteFreeProTwo.isFree 11).liftHom_apply]
    rfl
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun he s)

def BlocksLift {A : Type} [Group A] [TopologicalSpace A] (j : Place)
    (x : Len j → A) : Prop :=
  ∀ π : A →ₜ* H j, (∀ k, (π (x k)).base = column j k) → False

end UnitDistance.MixedTower.Relations
