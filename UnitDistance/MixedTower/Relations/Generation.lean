module

public import UnitDistance.MixedTower.Relations.Diagonal
public import UnitDistance.Upstream.Yamaguchi.GaloisCohomology.ProP.PresentationQuotientEquiv

@[expose] public section
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false

/-!
# The six classes normally generate

Each character is invariant under conjugation by the entire free
pro-two group. A six-dimensional cohomology bound now implies actual
normal generation. This gives the omitted tame consequence and lets
the infinite cut descend to the arithmetic group.
-/

noncomputable section
namespace UnitDistance.MixedTower.Relations
open ProCGroups ProCGroups.ProC ProCGroups.Presentations Groups GroupAugmentation ClassTwo
open ClassFieldTower.ProP ClassFieldTower.Cohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  (A : Dyadics) (L : Lifts) (π : Source →ₜ* G) (v : Source →ₜ* Multiplicative V)

def rel : ClosedSubgroup Source where
  toSubgroup := π.toMonoidHom.ker
  isClosed' := ProCGroups.ContinuousMonoidHom.isClosed_ker π

instance : (rel π).Normal := inferInstanceAs π.toMonoidHom.ker.Normal

def presentationEquiv (hs : Function.Surjective π) :
    (Source ⧸ (rel π : Subgroup Source)) ≃ₜ* G := by
  let e := QuotientGroup.quotientKerEquivOfSurjective π.toMonoidHom hs
  apply ProCGroups.ContinuousMulEquiv.ofBijectiveCompactToT2 e.toMonoidHom _ e.bijective
  apply (QuotientGroup.isQuotientMap_mk π.toMonoidHom.ker).continuous_iff.mpr
  exact π.continuous_toFun

def Generated : Prop :=
  π.toMonoidHom.ker ≤ closedNormalClosure (completionMap sourceGen '' others A L)

omit [CompactSpace G] in
theorem generation (hs : Function.Surjective π)
    (hmin : π.toMonoidHom.ker ≤ closedPowerCommutator 2 Source)
    (hread : Reads L v) (hv : ∀ s, π s = 1 → v s = 1)
    (ht : ∀ j, Hit A L π v j)
    [FiniteDimensional (ZMod 2) (continuousCohomologyZModPLifted 2 G 2)]
    (hd : Module.finrank (ZMod 2) (continuousCohomologyZModPLifted 2 G 2) ≤ 6) :
    Generated A L π := by
  classical
  let e := continuousCohomologyZModPLiftedLinearEquiv (p := 2) (presentationEquiv π hs) 2
  have : FiniteDimensional (ZMod 2)
      (continuousCohomologyZModPLifted 2 (Source ⧸ (rel π : Subgroup Source)) 2) :=
    e.finiteDimensional
  choose s hm hπ hδ using fun j => Hit.dual A L π v hread hv (ht j)
  let ρ (j : Place) : rel π := ⟨s j,hπ j⟩
  have hbase (i : Place) (r : rel π) : (rep v i r).base = 0 := by
    rw [rep_base, hv _ r.2]
    rfl
  let χ (i : Place) := centralCharacter (law i) (rep v i)
    (rel π : Subgroup Source) (hbase i) LinearMap.id
  have he : closedNormalClosure (Set.range s) = (rel π : Subgroup Source) := by
    apply SpecifiedRelators.closedNormalClosure_eq_of_dual_characters
      (FiniteFreeProTwo.isFree 11).hasOpenNormalBasisInClass (rel π) hmin ρ χ
    · intro i g r
      exact centralCharacter_conjNormal (law i) (rep v i) _ (hbase i) LinearMap.id g r
    · intro i j
      exact hδ j i
    · rw [← e.finrank_eq]
      exact hd
  change (rel π : Subgroup Source) ≤ _
  rw [← he]
  apply closedNormalClosure_le_closed_normal (closedNormalClosure_isClosed _)
  rintro _ ⟨j,rfl⟩
  exact subset_closedNormalClosure _ (hm j)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
theorem Generated.le_cut (h : Generated A L π) : π.toMonoidHom.ker ≤ Groups.kernel A L := by
  apply le_trans h
  apply closedNormalClosure_le_closed_normal (closedNormalClosure_isClosed _)
  exact Set.Subset.trans (Set.image_mono (others_subset A L)) (subset_closedNormalClosure _)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
theorem Generated.native (h : Generated A L π)
    (ht : π (completionMap sourceGen (nativeWord L)) = 1) : Native A L := by
  apply completedProTwoConsequence_of_normalClosure _ (FiniteFreeProTwo.isFree 11)
  exact h ht

end UnitDistance.MixedTower.Relations
