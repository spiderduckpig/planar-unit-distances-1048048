module

public import UnitDistance.MixedTower.Relations.Prescribe
public import UnitDistance.MixedTower.Relations.Generation
public import UnitDistance.MixedTower.Base.Frattini
public import UnitDistance.MixedTower.Groups.Model

@[expose] public section
set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# A minimal presentation with the required elementary labels

Following the lifting argument of Sqrt241.Generators.Source, choose a
basis in the Frattini quotient computed from the eleven S-unit radicals.
Arbitrary marked local elements can then be lifted to profinite words.
-/

noncomputable section
namespace UnitDistance.MixedTower.Relations
open ProCGroups ProCGroups.ProC ProCGroups.Generation ProCGroups.FiniteGeneration
open Groups GroupAugmentation ClassFieldTower.ProP ClassFieldTower.Cohomology
open Octic

variable {B : Type} [Field B] [NumberField B] (D : Base.Data B)

theorem lifts_generate (x : Letters → Base.Γ B)
    (hx : ∀ i, D.χ (x i) = Elementary.gen 11 i) :
    TopologicallyGenerates (Set.range x) := by
  let : (closedPowerCommutator 2 (Base.Γ B)).Normal := closedPowerCommutator_normal 2 _
  let e : powerCommutatorQuotient 2 (Base.Γ B) ≃* Base.V :=
    QuotientGroup.liftEquiv _ D.χ_surjective D.χ_ker.symm
  have heval (g : Base.Γ B) : e (powerCommutatorQuotientMk 2 (Base.Γ B) g) = D.χ g := rfl
  have ht : TopologicallyGenerates (Set.range (Elementary.gen 11)) := by
    rw [TopologicallyGenerates,Elementary.gen_top]
    exact top_unique (Subgroup.le_topologicalClosure _)
  have hgen := topologicallyGenerates_image_of_continuousSurjective
    e.symm.toMonoidHom continuous_of_discreteTopology e.symm.surjective ht
  change TopologicallyGenerates (e.symm '' Set.range (Elementary.gen 11)) at hgen
  apply (topologicallyGenerates_iff_powerCommutatorQuotient_image
    (has_basis B (Base.S B))).mpr
  have him : e.symm '' Set.range (Elementary.gen 11) =
      powerCommutatorQuotientMk 2 (Base.Γ B) '' Set.range x := by
    rw [← Set.range_comp,← Set.range_comp]
    congr 1
    funext i
    apply e.injective
    exact (e.apply_symm_apply _).trans (hx i).symm
  rwa [him] at hgen

structure Presentation where
  π : Source →ₜ* Base.Γ B
  onto : Function.Surjective π
  minimal : π.toMonoidHom.ker ≤ closedPowerCommutator 2 Source
  gen : ∀ i, D.χ (π (sourceGen i)) = Elementary.gen 11 i

theorem exists_presentation : Nonempty (Presentation D) := by
  choose x hx using fun i => D.χ_surjective (Elementary.gen 11 i)
  obtain ⟨π,hs,hm,hg⟩ := FiniteFreeProTwo.exists_minimal_surjection_for_generators
    (has_basis B (Base.S B)) 11 x (lifts_generate D x hx) D.generatorRank.2
  exact ⟨π,hs,hm,fun i => by rw [hg,hx]⟩

namespace Presentation
variable {D} (P : Presentation D)

abbrev vec : Source →ₜ* Base.V := D.χ.comp P.π

theorem vec_zero (s : Source) (h : P.π s = 1) : P.vec s = 1 :=
  (congrArg D.χ h).trans (map_one D.χ)

def discreteMap {Y : Type} [Group Y] [TopologicalSpace Y] [DiscreteTopology Y] [Finite Y] :
    Y →ₜ* ProfiniteGrp.ofFiniteGrp (FiniteGrp.of Y) :=
  ⟨MonoidHom.id _, continuous_of_discreteTopology⟩

theorem vec_word (w : SourceWords) :
    P.vec (completionMap sourceGen w) =
      completedWordEvaluation (Elementary.D 11) (Elementary.gen 11) w := by
  let r := (discreteMap (Y := Base.V)).comp P.vec
  have he : (fun i => r (sourceGen i)) = Elementary.gen 11 := funext P.gen
  have hh := completedWordEvaluation_completionMap sourceGen (Elementary.D 11) r w
  rw [he] at hh
  exact hh.symm

abbrev LettersAt := ∀ j : Groups.Index, Fin (arity j) → Base.Γ B

def Labelled (a : LettersAt (B := B)) : Prop :=
  ∀ j k, (D.χ (a j k)).toAdd = bits (label j k)

theorem lifts (a : LettersAt (B := B)) (ha : Labelled (D := D) a) (P : Presentation D) :
    ∃ L : Lifts, Realizes L ∧ ∀ j k, P.π (localWord L j k) = a j k := by
  have hs := completionMap_surjective sourceGen (FiniteFreeProTwo.isFree 11).generates_range
  choose L hL using fun j k => P.onto.comp hs (a j k)
  refine ⟨L,?_,hL⟩
  intro j k
  rw [← P.vec_word]
  change (D.χ (P.π (completionMap sourceGen (L j k)))).toAdd = _
  rw [show P.π (completionMap sourceGen (L j k)) = _ from hL j k,ha]

theorem reads (P : Presentation D) {L : Lifts} (h : Realizes L) : Reads L P.vec := by
  intro j k
  rw [localWord,P.vec_word]
  exact h (place j) k

theorem generated (P : Presentation D) (A : Dyadics) (L : Lifts) (h : Realizes L)
    (hh : ∀ j, Hit A L P.π P.vec j) : Generated A L P.π := by
  obtain ⟨hfin,hd⟩ := rank B D
  exact generation A L P.π P.vec P.onto P.minimal (P.reads h) P.vec_zero hh hd

end Presentation
end UnitDistance.MixedTower.Relations
