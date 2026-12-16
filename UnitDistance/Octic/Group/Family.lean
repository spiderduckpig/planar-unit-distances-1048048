module

public import UnitDistance.Octic.Group.Directions
public import UnitDistance.Octic.Group.Elementary
public import UnitDistance.GroupAugmentationCompletedGeneratorLifts

@[expose] public section
set_option autoImplicit false

/-!
# The twelve local groups of the octic presentation

Two dyadic factors, seven tame factors, and three cyclic factors.
Each local kernel is the full set of completed relations in the displayed
generators. The finite obstruction requires no further presentation
of the dyadic group and no assumption on its Hilbert polynomial.
-/

noncomputable section
namespace UnitDistance.Octic.Fox
open GroupAugmentation

def LocalGroup : Index → Type
  | .inl _ => Dyadic.Gamma
  | .inr (.inl _) => Elementary.D 2
  | .inr (.inr _) => Elementary.D 1

instance localGroup (j : Index) : Group (LocalGroup j) := by
  rcases j with _ | _ | _ <;> dsimp [LocalGroup] <;> infer_instance

instance localFinite (j : Index) : Finite (LocalGroup j) := by
  rcases j with _ | _ | _ <;> dsimp [LocalGroup] <;> infer_instance

def localGen : ∀ j : Index, Fin (arity j) → LocalGroup j
  | .inl _ => Dyadic.Gamma.gen
  | .inr (.inl _) => Elementary.gen 2
  | .inr (.inr _) => Elementary.gen 1

theorem localIsTwo (j : Index) : IsPGroup 2 (LocalGroup j) := by
  rcases j with _ | _ | _
  · exact Dyadic.Gamma.isTwo
  · exact Elementary.isTwo 2
  · exact Elementary.isTwo 1

theorem localGen_top (j : Index) :
    Subgroup.closure (Set.range (localGen j)) = ⊤ := by
  rcases j with _ | _ | _
  · exact Dyadic.Gamma.gen_top
  · exact Elementary.gen_top 2
  · exact Elementary.gen_top 1

abbrev SourceWords := CompletedWords (Fin 12)
abbrev Lifts := ∀ j : Index, Fin (arity j) → SourceWords

def localRelations (j : Index) : Set (CompletedWords (Fin (arity j))) :=
  {s | completedWordEvaluation (LocalGroup j) (localGen j) s = 1}

def relations (lifts : Lifts) : Set SourceWords :=
  completedGeneratorRelationFamily (fun j => Fin (arity j)) lifts localRelations

variable {P : Type} [Group P] (f : ∀ j : Index, LocalGroup j →* P)

structure Detected : Prop where
  dyadic : ∀ i : Fin 2, Dyadic.Gamma.Detected (f (.inl i))
  tame : ∀ (i : Fin 7) x,
    f (.inr (.inl i)) x ∈ dimensionSubgroup (ZMod 2) P 2 → x = 1
  cyclic : ∀ (i : Fin 3) x,
    f (.inr (.inr i)) x ∈ dimensionSubgroup (ZMod 2) P 2 → x = 1

def allDirections (h : Detected f) (j : Index) : Directions (f j) (weight j) := by
  rcases j with i | i | i
  · exact Dyadic.Gamma.directions _ (h.dyadic i)
  · exact Elementary.directions (d := 2) _ (h.tame i)
  · exact Elementary.directions (d := 1) _ (h.cyclic i)

/-- There is no finite pro-2 group with the given local kernels in
the twelve generators that passes the three low-degree tests. -/
theorem obstruction [Finite P] (hP : IsPGroup 2 P)
    (g : Fin 12 → P) (hgen : Subgroup.closure (Set.range g) = ⊤)
    (lifts : Lifts)
    (hlifts : ∀ j i, completedWordEvaluation P g (lifts j i) = f j (localGen j i))
    (hdet : Detected f)
    (hpres : CompletedProTwoPresentation P g (relations lifts)) : False := by
  obtain ⟨words, hw, hcov⟩ := exists_literal_family_row_coverage P g
    (fun j => Fin (arity j)) LocalGroup localGen f lifts hlifts localRelations
    (fun _ _ h => h)
  exact no_finite_presentation P hP g hgen LocalGroup localGen f words localIsTwo
    localGen_top hw (allDirections f hdet) (relations lifts) hpres hcov

end UnitDistance.Octic.Fox
