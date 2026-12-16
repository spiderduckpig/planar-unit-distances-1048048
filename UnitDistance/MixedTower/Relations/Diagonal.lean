module

public import UnitDistance.MixedTower.Relations.OffDiagonal
public import UnitDistance.MixedTower.Relations.Factor
public import UnitDistance.MixedTower.Relations.Blocked
public import UnitDistance.MixedTower.Groups.Native

@[expose] public section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

/-!
# Local words detected by the six tests

An actual local absolute group maps both to the global group and to
the selected finite local group. If every word killed in both targets
were killed by the test, the test would lift the local characters.
-/

noncomputable section
namespace UnitDistance.MixedTower.Relations
open ProCGroups ProCGroups.ProC Groups GroupAugmentation ClassTwo

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  (A : Dyadics) (L : Lifts) (π : Source →ₜ* G) (v : Source →ₜ* Multiplicative V)

abbrev loadWord (j : Place) := completionMap (localWord L (place j))

def Hit (j : Place) : Prop := ∃ w : CompletedWords (Len j),
  w ∈ localRelations A (place j) ∧ π (loadWord L j w) = 1 ∧
    (rep v j (loadWord L j w)).central = 1

def Reads : Prop := ∀ j k, (v (localWord L (place j) k)).toAdd = column j k

theorem hit (j : Place) (hg : HasPGroupOpenNormalBasis 2 G)
    (hread : Reads L v) (hv : ∀ s, π s = 1 → v s = 1)
    {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]
    (x : Len j → B) (hx : Generates x) (hb : BlocksLift j x)
    (ρ : B →ₜ* G)
    (δ : B →ₜ* ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (LocalGroup A (place j))))
    (hρ : ∀ k, π (localWord L (place j) k) = ρ (x k))
    (hδ : ∀ k, δ (x k) = localGen A (place j) k) : Hit A L π v j := by
  by_contra hn
  let : Finite (ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (LocalGroup A (place j)))) :=
    inferInstanceAs (Finite (LocalGroup A (place j)))
  let g := ρ.prod δ
  let f := g.comp (completionMap x)
  let p := (rep v j).comp (loadWord L j)
  have hs : ∀ a, ∃ w, f w = g a := by
    intro a
    obtain ⟨w,h1,h2⟩ := hx.simultaneous ρ δ hg (localIsTwo A (place j)) a
    exact ⟨w,Prod.ext h1 h2⟩
  have hk : ∀ w, f w = 1 → p w = 1 := by
    intro w hw
    have h1 : ρ (completionMap x w) = 1 := congrArg Prod.fst hw
    have h2 : δ (completionMap x w) = 1 := congrArg Prod.snd hw
    have hloc : w ∈ localRelations A (place j) := by
      change completedWordEvaluation _ (localGen A (place j)) w = 1
      rw [← completedWordEvaluation_completionMap x _ δ] at h2
      simpa only [hδ] using h2
    have hglob : π (loadWord L j w) = 1 := by
      rw [loadWord,completionMap_comp_continuous]
      simp only [hρ]
      rwa [completionMap_comp_continuous] at h1
    have hz : (p w).central ≠ 1 := fun he => hn ⟨w,hloc,hglob,he⟩
    apply GroupModel.ext
    · change (rep v j (loadWord L j w)).base = 0
      rw [rep_base,hv _ hglob]
      rfl
    · exact (by decide +kernel : ∀ y : F, y ≠ 1 → y = 0) _ hz
  obtain ⟨τ,hτ⟩ := pullback f g p hs hk
  apply hb τ
  intro k
  rw [hτ _ (wordCompletion _ (FreeGroup.of k)) (by
    change g (completionMap x _) = _
    rw [completionMap_generator])]
  change (rep v j (completionMap (localWord L (place j)) _)).base = _
  rw [completionMap_generator, rep_base, hread]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
theorem Hit.dual (hread : Reads L v) (hv : ∀ s, π s = 1 → v s = 1)
    {j : Place} (hh : Hit A L π v j) :
    ∃ s ∈ completionMap sourceGen '' others A L, π s = 1 ∧
      ∀ i, (rep v i s).central = if i = j then 1 else 0 := by
  obtain ⟨w,hlocal,hglob,hdiag⟩ := hh
  refine ⟨loadWord L j w,?_,hglob,fun i => ?_⟩
  · exact ⟨_,⟨⟨place j,nonomitted j⟩,w,hlocal,rfl⟩,
      completionMap_generatorSubstitution sourceGen (L (place j)) w⟩
  split
  next he => subst i; exact hdiag
  next he =>
    apply off_diagonal he ((rep v i).comp (loadWord L j)) _ w
    · change (rep v i (loadWord L j w)).base = _
      rw [rep_base,hv _ hglob]
      rfl
    · intro k
      change (rep v i (completionMap (localWord L (place j)) _)).base = _
      rw [completionMap_generator, rep_base,hread]

end UnitDistance.MixedTower.Relations
