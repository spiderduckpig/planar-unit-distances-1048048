module

public import UnitDistance.MixedTower.Groups.Exact
public import UnitDistance.MixedTower.Groups.Quotient
public import UnitDistance.Octic.Short.Tame

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-!
# The arithmetic input to the mixed tower infinitude test

Require the native tame relator over 5 to vanish in every finite
2-quotient which kills the relations at the *other* places. The
omitted local block is excluded even from the test of consequences.
This is the only input beyond the table of linear terms.

Choose literal representatives once, matching both values and Fox
derivatives. The same words then work for both relation families.
-/

noncomputable section
namespace UnitDistance.MixedTower.Groups
open GroupAugmentation
open Octic.Short (K)
open Blocks
open Octic

variable (A : Dyadics) (L : Lifts)

def subfamily {I : Type} (p : I → Index) : Set SourceWords :=
  completedGeneratorRelationFamily (fun i => Fin (arity (p i)))
    (fun i => L (p i)) (fun i => localRelations A (p i))

def others : Set SourceWords := subfamily A L (fun j : Other => j.val)

theorem others_subset : others A L ⊆ relations A L := by
  rintro _ ⟨j,s,hs,rfl⟩
  exact ⟨j.val,s,hs,rfl⟩

def nativeWord : SourceWords :=
  completedGeneratorSubstitution (L omitted) (wordCompletion (Fin 2) Octic.Short.Tame.rel)

def Native : Prop := CompletedProTwoConsequence (others A L) (nativeWord L)

namespace Literal
variable [Finite (Cut A L)]

def words : Words := fun j =>
  (exists_literal_affine_lifts (Cut A L) (generators A L) (L j)).choose

theorem affine (j : Index) (i : Fin (arity j)) :
    foxLift K (Cut A L) (generators A L) (words A L j i) =
      completedFoxLift (Cut A L) (generators A L) (L j i) :=
  (exists_literal_affine_lifts (Cut A L) (generators A L) (L j)).choose_spec i

theorem values (j : Index) (i : Fin (arity j)) :
    FreeGroup.lift (generators A L) (words A L j i) = localMap A L j (localGen A j i) :=
  (literal_affine_lifts_evaluation (Cut A L) (generators A L)
    (L j) (words A L j) (affine A L j) i).trans (evaluation A L j i)

theorem covers {I : Type} (p : I → Index) :
    CompletedFoxRowCoverage (Cut A L) (generators A L)
      (fun i => Fin (arity (p i))) (fun i => words A L (p i)) (subfamily A L p) := by
  rintro _ ⟨j,s,hs,rfl⟩
  refine ⟨j,s,?_,?_⟩
  · change completedWordEvaluation (LocalGroup A (p j)) (localGen A (p j)) s = 1 at hs
    simp_rw [values A L]
    rw [completedWordEvaluation_naturality,hs,map_one]
  · exact completedGeneratorSubstitution_derivative_eq (Cut A L) (generators A L)
      (L (p j)) (words A L (p j)) (affine A L (p j)) s

theorem span : (foxMap K (Cut A L) (generators A L)).ker =
    ⨆ j, globalFoxBlock (Cut A L) (generators A L) (words A L j) :=
  foxKernel_eq_blocks_of_rowCoverage (Cut A L) (generators A L) (fun j => Fin (arity j))
    (words A L) (isTwo A L) (generates A L) (relations A L) (presentation A L) (covers A L id)

abbrev a : Fin 2 → Cut A L := gen (generators A L) (words A L) omitted

theorem common (h : Native A L) :
    foxSubstitution K (Cut A L) (generators A L) (words A L omitted)
      (foxDerivative K (Cut A L) (a A L) Octic.Short.Tame.rel) ∈
    ⨆ j : Other, globalFoxBlock (Cut A L) (generators A L) (words A L j.val) := by
  have hd := completedFoxDerivative_mem_of_proTwoConsequence (Cut A L) (generators A L)
    (isTwo A L) (others A L)
    (fun r hr => (presentation A L).relators_vanish r (others_subset A L hr)) (nativeWord L) h
  have hb := completedRelationModule_restrict_le_blocks_of_rowCoverage (Cut A L) (generators A L)
    (fun i : Other => Fin (arity i.val)) (fun i => words A L i.val)
    (others A L) (covers A L (fun i : Other => i.val)) hd
  rw [nativeWord,completedGeneratorSubstitution_derivative_eq (Cut A L) (generators A L)
    (L omitted) (words A L omitted) (affine A L omitted),
    completedFoxDerivative_substitution] at hb
  erw [completedFoxDerivative_word (Cut A L) (a A L) Octic.Short.Tame.rel] at hb
  exact hb

theorem relation (q : Labels (generators A L) (words A L)) (h : Native A L) :
    Nonempty (Relation (generators A L) (words A L)) := by
  have he (i : Fin 2) : a A L i = localMap A L omitted (Elementary.gen 2 i) := values A L _ _
  have hs : a A L 0 ^ 2 = 1 := by
    rw [he,← map_pow,show (Elementary.gen 2 0)^2 = 1 by
      apply Multiplicative.toAdd.injective
      ext i
      simp [pow_two,CharTwo.add_self_eq_zero],map_one]
  have hc : a A L 1 * a A L 0 = a A L 0 * a A L 1 := by
    rw [he,he,← map_mul,← map_mul,mul_comm (Elementary.gen 2 1)]
  exact relation_of_common q _ (Octic.Short.Tame.cycle _ hs hc)
    (Octic.Short.Tame.first _ hs hc) (Octic.Short.Tame.second _ hs hc) (common A L h)

end Literal
end UnitDistance.MixedTower.Groups
