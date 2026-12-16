module

public import UnitDistance.MixedTower.Groups.Family
public import UnitDistance.ProTwoCompletedLocalFamily
public import UnitDistance.ProTwoFiniteQuotient
public import UnitDistance.FiniteFreeProTwo
public import UnitDistance.Upstream.Yamaguchi.ProCGroups.Topologies.QuotientMaps

@[expose] public section
set_option autoImplicit false

/-!
# The cut quotient of the free pro-2 group on eleven generators

Only the local generator lifts vary. The quotient is defined by imposing
the full local kernels. We record the presentation that results under
the assumption of finiteness.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace UnitDistance.MixedTower.Groups
open GroupAugmentation ProCGroups ProCGroups.Presentations

abbrev Source := FiniteFreeProTwo.Carrier 11
abbrev sourceGen := FiniteFreeProTwo.generator 11

variable (A : Dyadics) (L : Lifts)

def localWord (j : Index) (i : Fin (arity j)) : Source := completionMap sourceGen (L j i)

def kernel : Subgroup Source := closedNormalClosure (completionMap sourceGen '' relations A L)

instance kernel_normal : (kernel A L).Normal := inferInstanceAs (closedNormalClosure _).Normal

instance kernel_closed : IsClosed (kernel A L : Set Source) := closedNormalClosure_isClosed _

abbrev Cut := Source ⧸ kernel A L

def project : Source →ₜ* Cut A L := ⟨QuotientGroup.mk' (kernel A L), QuotientGroup.continuous_mk⟩

theorem project_surjective : Function.Surjective (project A L) := QuotientGroup.mk'_surjective _

theorem project_ker : (project A L).toMonoidHom.ker = kernel A L := by
  ext g
  exact QuotientGroup.eq_one_iff g

theorem local_surjective (j : Index) : Function.Surjective (FreeGroup.lift (localGen A j)) := by
  intro y
  have hr : Subgroup.closure (Set.range (localGen A j)) ≤
      (FreeGroup.lift (localGen A j)).range := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨FreeGroup.of i, FreeGroup.lift_apply_of⟩
  exact hr (by rw [localGen_top]; trivial : y ∈ Subgroup.closure (Set.range (localGen A j)))

theorem local_ker (j : Index) : (FreeGroup.lift (localGen A j)).ker ≤
    (FreeGroup.lift (fun i => project A L (localWord L j i))).ker := by
  intro w hw
  change FreeGroup.lift (localGen A j) w = 1 at hw
  change FreeGroup.lift (fun i => project A L (localWord L j i)) w = 1
  have he : (project A L).toMonoidHom.comp (FreeGroup.lift (localWord L j)) =
      FreeGroup.lift (fun i => project A L (localWord L j i)) := by
    apply FreeGroup.ext_hom
    intro i
    simp
  rw [← he]
  change FreeGroup.lift (localWord L j) w ∈ (project A L).toMonoidHom.ker
  rw [project_ker]
  apply subset_closedNormalClosure
  refine ⟨completedGeneratorSubstitution (L j) (wordCompletion _ w),
    ⟨j,wordCompletion _ w, ?_,rfl⟩, ?_⟩
  · change completedWordEvaluation (LocalGroup A j) (localGen A j) (wordCompletion _ w) = 1
    rwa [completedWordEvaluation_word]
  · rw [completionMap_generatorSubstitution, completionMap_word]
    rfl

def localMap (j : Index) : LocalGroup A j →* Cut A L :=
  (FreeGroup.lift (localGen A j)).liftOfSurjective (local_surjective A j)
    ⟨FreeGroup.lift (fun i => project A L (localWord L j i)), local_ker A L j⟩

theorem localMap_gen (j : Index) (i : Fin (arity j)) :
    localMap A L j (localGen A j i) = project A L (localWord L j i) := by
  have h : localMap A L j (FreeGroup.lift (localGen A j) (FreeGroup.of i)) =
      FreeGroup.lift (fun k => project A L (localWord L j k)) (FreeGroup.of i) :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  simpa only [FreeGroup.lift_apply_of] using h

section
variable [Finite (Cut A L)]

def finiteProjection :
    Source →ₜ* ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (Cut A L)) where
  toMonoidHom := (project A L).toMonoidHom
  continuous_toFun := by
    have hi : @Continuous (Cut A L)
        (ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (Cut A L)))
        (inferInstance : TopologicalSpace (Cut A L))
        (ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (Cut A L))).toProfinite.toTop.str
        (fun p => p) := continuous_of_discreteTopology
    exact hi.comp (project A L).continuous

def generators (i : Fin 11) := project A L (sourceGen i)

theorem isTwo : IsPGroup 2 (Cut A L) :=
  isPGroup_of_freeProTwo_surjective sourceGen (FiniteFreeProTwo.isFree 11)
    (project A L) (project_surjective A L)

theorem generates : Subgroup.closure (Set.range (generators A L)) = ⊤ :=
  generates_of_freeProTwo_surjective sourceGen (FiniteFreeProTwo.isFree 11)
    (project A L) (project_surjective A L)

theorem presentation : CompletedProTwoPresentation (Cut A L) (generators A L) (relations A L) :=
  completedProTwoPresentation_of_closed_kernel sourceGen
    (FiniteFreeProTwo.isFree 11) (Cut A L) (finiteProjection A L) (relations A L) (project_ker A L)

theorem evaluation (j : Index) (i : Fin (arity j)) :
    completedWordEvaluation (Cut A L) (generators A L) (L j i) = localMap A L j (localGen A j i) := by
  rw [localMap_gen]
  exact completedWordEvaluation_completionMap sourceGen (Cut A L) (finiteProjection A L) _

end

section

variable {Q : Type} [Group Q]

/-- Equality on the displayed local generators determines the whole map. -/
theorem local_ext (j : Index) {a b : LocalGroup A j →* Q}
    (h : ∀ i, a (localGen A j i) = b (localGen A j i)) : a = b := by
  have he : a.comp (FreeGroup.lift (localGen A j)) =
      b.comp (FreeGroup.lift (localGen A j)) := by
    apply FreeGroup.ext_hom
    intro i
    simpa only [MonoidHom.comp_apply,FreeGroup.lift_apply_of] using h i
  ext x
  obtain ⟨w,rfl⟩ := local_surjective A j x
  exact DFunLike.congr_fun he w

end

end UnitDistance.MixedTower.Groups
