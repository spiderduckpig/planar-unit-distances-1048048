module

public import UnitDistance.BinaryTower.DirectObstruction
public import UnitDistance.BinaryTower.DirectHit
public import UnitDistance.MixedTower.Interface.Restriction
public import UnitDistance.MixedTower.Relations.Simultaneous

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

/-! For either actual completion, every finite local 2-quotient supplies
a word that is trivial there and normally generates the arithmetic
kernel. Only the same sixth character is used at the two places. -/

noncomputable section
open WithZero NumberField IsDedekindDomain
open scoped NumberField
open UnitDistance.MixedTower.Relations

namespace UnitDistance.BinaryTower.DirectRelations

open UnitDistance.Sqrt241.ProP UnitDistance.Sqrt241.Relation
open ProCGroups ProCGroups.ProC ProCGroups.Presentations
open UnitDistance.MixedTower.Groups (Source)
open GroupAugmentation
open Direct (B)
open UnitDistance.MixedTower.Interface (Abs embed absolute absolute_action embed_base)
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

namespace Eleven
abbrev LocalGal (j : Fin 2) := Abs (dyads j)

def res (j : Fin 2) : LocalGal j →ₜ* Γ :=
  (absoluteToMaximalProPOutside B 2 Support).comp (absolute (dyads j))

def localRoot (j : Fin 2) (i : Fin 11) : AlgebraicClosure (Adic j) :=
  embed (dyads j) (root i)

theorem localRoot_sq (j : Fin 2) (i : Fin 11) :
    localRoot j i ^ 2 =
      algebraMap (Adic j) _ (algebraMap B (Adic j) (d i)) := by
  rw [localRoot,← map_pow,← embed_base]
  exact congrArg (embed (dyads j)) (sqrtRoot_sq (d i))

theorem localRoot_ne (j : Fin 2) (i : Fin 11) : localRoot j i ≠ 0 :=
  (map_ne_zero_iff _ (embed (dyads j)).injective).mpr
    (show (root i : AlgebraicClosure B) ≠ 0 from fun h => root_ne i (Subtype.ext h))

theorem res_action (j : Fin 2) (σ : LocalGal j) (x : Omega) :
    σ (embed (dyads j) x) = embed (dyads j) (res j σ x) := by
  rw [absolute_action]
  exact (congrArg (embed (dyads j)) (absoluteToMaximalProPOutside_apply B 2 Support
    (absolute (dyads j) σ) x)).symm

theorem res_zero (j : Fin 2) (i : Fin 11) (σ : LocalGal j) :
    (χ (res j σ)).toAdd i = 0 ↔ σ (localRoot j i) = localRoot j i := by
  rw [χ_zero_iff,localRoot,res_action,(embed (dyads j)).injective.eq_iff]
  exact Subtype.ext_iff

namespace Presentation
variable (P : Presentation) (j : Fin 2)
  {I D : Type} [Group D] [Finite D] [TopologicalSpace D] [DiscreteTopology D]

def liftLetters (x : I → LocalGal j) (i : I) : Source :=
  (P.onto (res j (x i))).choose

theorem liftLetters_spec (x : I → LocalGal j) (i : I) :
    P.π (P.liftLetters j x i) = res j (x i) :=
  (P.onto (res j (x i))).choose_spec

theorem field_zero (T F : Type) [Field T] [NumberField T] [Field F] [Algebra T F] :
    CharZero F := charZero_of_injective_algebraMap (algebraMap T F).injective

theorem relation (x : I → LocalGal j) (hx : Generates x)
    (δ : LocalGal j →ₜ* D) (hd : IsPGroup 2 D)
    (l : I → Source) (hl : ∀ i, P.π (l i) = res j (x i)) :
    ∃ w : CompletedWords I, δ (completionMap x w) = 1 ∧
      P.π (completionMap l w) = 1 ∧ (P.readDiag 5 (completionMap l w)).central = 1 ∧
      closedNormalClosure ({completionMap l w} : Set Source) = P.π.toMonoidHom.ker := by
  let _ : CharZero (Adic j) := field_zero B (Adic j)
  refine P.simultaneous_generator 5 (localRoot_sq j 5) (localRoot_ne j 5) (sixth_non_norm j)
    (res j) δ (completionMap l) (δ.comp (completionMap x)) ?_ (res_zero j 5)
  intro σ
  obtain ⟨w,hg,hd'⟩ := hx.simultaneous (res j) δ (has_basis B Support) hd σ
  refine ⟨w,?_,hd'⟩
  rw [completionMap_comp_continuous]
  simp only [hl]
  rwa [completionMap_comp_continuous] at hg

end Presentation
end Eleven

end UnitDistance.BinaryTower.DirectRelations
