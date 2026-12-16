module

public import UnitDistance.BinaryTower.DirectSource
public import UnitDistance.BinaryTower.DirectCarry
public import UnitDistance.ClassTwoCentralCharacters

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

/-! The central test on just one of the original unit coordinates.
Any word of the true relation subgroup with nonzero carry normally
generates the whole subgroup. -/

noncomputable section
open WithZero NumberField IsDedekindDomain
open scoped NumberField
open UnitDistance.MixedTower.Relations

namespace UnitDistance.BinaryTower.DirectRelations

open ProCGroups ProCGroups.ProC ProCGroups.Generation ProCGroups.FiniteGeneration
open ProCGroups.Presentations
open ClassFieldTower.ProP ClassFieldTower.Cohomology
open Direct (B)
open Octic
open UnitDistance.MixedTower.Groups (Source sourceGen)
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

namespace Eleven

open ClassTwo
abbrev Space := Fin 11 → ZMod 2

def diagLaw (i : Fin 11) : Space →ₗ[ZMod 2] Space →ₗ[ZMod 2] ZMod 2 :=
  (LinearMap.proj i : Space →ₗ[ZMod 2] ZMod 2).smulRight (LinearMap.proj i)

abbrev Diag (i : Fin 11) :=
  ClassTwo.GroupModel (R := ZMod 2) (V := Space) (W := ZMod 2) (diagLaw i)

instance (i : Fin 11) : TopologicalSpace (Diag i) := ⊥
instance (i : Fin 11) : DiscreteTopology (Diag i) := ⟨rfl⟩

theorem diag_two (i : Fin 11) : IsPGroup 2 (Diag i) := by
  apply IsPGroup.of_card (n := 12)
  rw [Nat.card_congr (GroupModel.equivProd (diagLaw i)),Nat.card_prod,Nat.card_fun]
  simp [Space]

def forgetDiag (i : Fin 11) : Diag i →ₜ* V :=
  ⟨GroupModel.baseHom (diagLaw i),continuous_of_discreteTopology⟩

namespace Presentation
variable (P : Presentation) (i : Fin 11)

abbrev coords : Source →ₜ* V := χ.comp P.π

def readDiag : Source →ₜ* Diag i :=
  (FiniteFreeProTwo.isFree 11).liftHom (finite_basis (diag_two i))
    (fun k => ⟨(P.coords (sourceGen k)).toAdd,0⟩) continuous_of_discreteTopology

theorem read_base (s : Source) : (P.readDiag i s).base = (χ (P.π s)).toAdd := by
  have he : ((forgetDiag i).comp (P.readDiag i)).toMonoidHom = P.coords.toMonoidHom := by
    apply (FiniteFreeProTwo.isFree 11).hom_ext (finite_basis elem_two)
      ((forgetDiag i).comp (P.readDiag i)).continuous P.coords.continuous
    intro k
    change forgetDiag i (P.readDiag i (sourceGen k)) = _
    unfold readDiag
    rw [(FiniteFreeProTwo.isFree 11).liftHom_apply]
    rfl
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun he s)

theorem normally (s : Source) (hs : P.π s = 1) (h : (P.readDiag i s).central = 1) :
    closedNormalClosure ({s} : Set Source) = P.π.toMonoidHom.ker := by
  have : FiniteDimensional (ZMod 2) (continuousCohomologyZModPLifted 2 Γ 2) := one_relation.1
  let e := continuousCohomologyZModPLiftedLinearEquiv (p:=2) (presentationEquiv P.π P.onto) 2
  have : FiniteDimensional (ZMod 2)
      (continuousCohomologyZModPLifted 2 (Source ⧸ (rel P.π : Subgroup Source)) 2) :=
    e.finiteDimensional
  have hbase (r : rel P.π) : (P.readDiag i r).base = 0 := by
    rw [P.read_base,show P.π r.val = 1 from r.property,map_one]
    rfl
  let φ := centralCharacter (diagLaw i) (P.readDiag i) (rel P.π : Subgroup Source) hbase LinearMap.id
  let ρ : Fin 1 → rel P.π := fun _ => ⟨s,hs⟩
  have hx : closedNormalClosure (Set.range (fun j => (ρ j : Source))) =
      (rel P.π : Subgroup Source) := by
    apply SpecifiedRelators.closedNormalClosure_eq_of_dual_characters
      (FiniteFreeProTwo.isFree 11).hasOpenNormalBasisInClass (rel P.π) P.minimal ρ (fun _ => φ)
    · exact fun _ g r => centralCharacter_conjNormal (diagLaw i) (P.readDiag i)
        _ hbase LinearMap.id g r
    · intro j k
      rw [if_pos (Subsingleton.elim j k)]
      exact h
    · rw [← e.finrank_eq]
      exact one_relation.2
  change closedNormalClosure {s} = (rel P.π : Subgroup Source)
  rw [← hx,show Set.range (fun j => (ρ j : Source)) = {s} from Set.range_const]

end Presentation
end Eleven

end UnitDistance.BinaryTower.DirectRelations
