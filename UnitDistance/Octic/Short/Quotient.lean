module

public import UnitDistance.Octic.Short.Family
public import UnitDistance.ProTwoCompletedLocalFamily
public import UnitDistance.ProTwoFiniteQuotient
public import UnitDistance.FiniteFreeProTwo
public import UnitDistance.Upstream.Yamaguchi.ProCGroups.Topologies.QuotientMaps

@[expose] public section
set_option autoImplicit false

/-!
# The cut quotient of the free pro-2 group on twelve generators

Only the local generator lifts vary. The quotient is defined by imposing
the full local kernels. We record the presentation that results under
the assumption of finiteness.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace UnitDistance.Octic.Short
open GroupAugmentation ProCGroups ProCGroups.Presentations

abbrev Source := FiniteFreeProTwo.Carrier 12
abbrev sourceGen := FiniteFreeProTwo.generator 12

variable (L : Lifts)

def localWord (j : Index) (i : Fin (arity j)) : Source := completionMap sourceGen (L j i)

def kernel : Subgroup Source := closedNormalClosure (completionMap sourceGen '' relations L)

instance kernel_normal : (kernel L).Normal := inferInstanceAs (closedNormalClosure _).Normal

instance kernel_closed : IsClosed (kernel L : Set Source) := closedNormalClosure_isClosed _

abbrev Cut := Source ⧸ kernel L

def project : Source →ₜ* Cut L := ⟨QuotientGroup.mk' (kernel L), QuotientGroup.continuous_mk⟩

theorem project_surjective : Function.Surjective (project L) := QuotientGroup.mk'_surjective _

theorem project_ker : (project L).toMonoidHom.ker = kernel L := by
  ext g
  exact QuotientGroup.eq_one_iff g

theorem local_surjective (j : Index) : Function.Surjective (FreeGroup.lift (localGen j)) := by
  intro y
  have hr : Subgroup.closure (Set.range (localGen j)) ≤
      (FreeGroup.lift (localGen j)).range := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨FreeGroup.of i, FreeGroup.lift_apply_of⟩
  exact hr (by rw [localGen_top]; trivial : y ∈ Subgroup.closure (Set.range (localGen j)))

theorem local_ker (j : Index) : (FreeGroup.lift (localGen j)).ker ≤
    (FreeGroup.lift (fun i => project L (localWord L j i))).ker := by
  intro w hw
  change FreeGroup.lift (localGen j) w = 1 at hw
  change FreeGroup.lift (fun i => project L (localWord L j i)) w = 1
  have he : (project L).toMonoidHom.comp (FreeGroup.lift (localWord L j)) =
      FreeGroup.lift (fun i => project L (localWord L j i)) := by
    apply FreeGroup.ext_hom
    intro i
    simp
  rw [← he]
  change FreeGroup.lift (localWord L j) w ∈ (project L).toMonoidHom.ker
  rw [project_ker]
  apply subset_closedNormalClosure
  refine ⟨completedGeneratorSubstitution (L j) (wordCompletion _ w),
    ⟨j,wordCompletion _ w, ?_,rfl⟩, ?_⟩
  · change completedWordEvaluation (LocalGroup j) (localGen j) (wordCompletion _ w) = 1
    rwa [completedWordEvaluation_word]
  · rw [completionMap_generatorSubstitution, completionMap_word]
    rfl

def localMap (j : Index) : LocalGroup j →* Cut L :=
  (FreeGroup.lift (localGen j)).liftOfSurjective (local_surjective j)
    ⟨FreeGroup.lift (fun i => project L (localWord L j i)), local_ker L j⟩

theorem localMap_gen (j : Index) (i : Fin (arity j)) :
    localMap L j (localGen j i) = project L (localWord L j i) := by
  have h : localMap L j (FreeGroup.lift (localGen j) (FreeGroup.of i)) =
      FreeGroup.lift (fun k => project L (localWord L j k)) (FreeGroup.of i) :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  simpa only [FreeGroup.lift_apply_of] using h

section
variable [Finite (Cut L)]

def finiteProjection :
    Source →ₜ* ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (Cut L)) where
  toMonoidHom := (project L).toMonoidHom
  continuous_toFun := by
    have hi : @Continuous (Cut L)
        (ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (Cut L)))
        (inferInstance : TopologicalSpace (Cut L))
        (ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (Cut L))).toProfinite.toTop.str
        (fun p => p) := continuous_of_discreteTopology
    exact hi.comp (project L).continuous

def generators (i : Fin 12) := project L (sourceGen i)

theorem isTwo : IsPGroup 2 (Cut L) :=
  isPGroup_of_freeProTwo_surjective sourceGen (FiniteFreeProTwo.isFree 12)
    (project L) (project_surjective L)

theorem generates : Subgroup.closure (Set.range (generators L)) = ⊤ :=
  generates_of_freeProTwo_surjective sourceGen (FiniteFreeProTwo.isFree 12)
    (project L) (project_surjective L)

theorem presentation : CompletedProTwoPresentation (Cut L) (generators L) (relations L) :=
  completedProTwoPresentation_of_closed_kernel sourceGen
    (FiniteFreeProTwo.isFree 12) (Cut L) (finiteProjection L) (relations L) (project_ker L)

theorem evaluation (j : Index) (i : Fin (arity j)) :
    completedWordEvaluation (Cut L) (generators L) (L j i) = localMap L j (localGen j i) := by
  rw [localMap_gen]
  exact completedWordEvaluation_completionMap sourceGen (Cut L) (finiteProjection L) _

end

section

variable {Q : Type} [Group Q]

/-- Detection descends along any homomorphism to a test group. -/
theorem detected_of_comp {P : Type} [Group P]
    (f : ∀ j : Index, LocalGroup j →* P)
    (q : P →* Q) (h : Detected (fun j => q.comp (f j))) : Detected f := by
  have hm (j : Index) (n : ℕ) (x : LocalGroup j) (hx : f j x ∈ dimensionSubgroup (ZMod 2) P n) :
      q.comp (f j) x ∈ dimensionSubgroup (ZMod 2) Q n :=
    map_dimensionSubgroup_le (ZMod 2) P q n ⟨_,hx,rfl⟩
  refine ⟨fun i => ⟨?_,?_⟩, fun i x hx => h.tame i x (hm _ 2 x hx),
    fun i x hx => h.cyclic i x (hm _ 2 x hx)⟩
  · intro g hg
    exact (h.dyadic i).first g (hm (.inl i) 2 g hg)
  · intro g hu hx hg
    exact (h.dyadic i).second g hu hx (hm (.inl i) 3 g hg)

/-- Equality on the displayed local generators determines the whole map. -/
theorem local_ext (j : Index) {a b : LocalGroup j →* Q}
    (h : ∀ i, a (localGen j i) = b (localGen j i)) : a = b := by
  have he : a.comp (FreeGroup.lift (localGen j)) =
      b.comp (FreeGroup.lift (localGen j)) := by
    apply FreeGroup.ext_hom
    intro i
    simpa only [MonoidHom.comp_apply,FreeGroup.lift_apply_of] using h i
  ext x
  obtain ⟨w,rfl⟩ := local_surjective j x
  exact DFunLike.congr_fun he w

end

end UnitDistance.Octic.Short
