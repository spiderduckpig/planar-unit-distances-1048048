module

public import UnitDistance.Octic.Short.Directions
public import UnitDistance.Octic.Group.Elementary
public import UnitDistance.GroupAugmentationCompletedGeneratorLifts

@[expose] public section
set_option autoImplicit false

/-!
# Eleven local factors for the shorter cut

We include both generators at the exceptional prime over 5 in a single
elementary block. A separate relation among the blocks will be needed.
-/

noncomputable section
namespace UnitDistance.Octic.Short
open GroupAugmentation

abbrev Index := Fin 2 ⊕ Option (Fin 7) ⊕ Unit

def arity : Index → ℕ
  | .inl _ => 5
  | .inr (.inl _) => 2
  | .inr (.inr _) => 1

def rank : Index → ℕ
  | .inl _ => 10
  | .inr (.inl _) => 2
  | .inr (.inr _) => 1

def weight : (j : Index) → Fin (rank j) → ℕ
  | .inl _ => dyadicWeights
  | .inr (.inl _) => fun _ => 1
  | .inr (.inr _) => fun _ => 1

def LocalGroup : Index → Type
  | .inl _ => Gamma
  | .inr (.inl _) => Elementary.D 2
  | .inr (.inr _) => Elementary.D 1

instance localGroup (j : Index) : Group (LocalGroup j) := by
  rcases j with _ | _ | _ <;> dsimp [LocalGroup] <;> infer_instance

instance localFinite (j : Index) : Finite (LocalGroup j) := by
  rcases j with _ | _ | _ <;> dsimp [LocalGroup] <;> infer_instance

def localGen : ∀ j : Index, Fin (arity j) → LocalGroup j
  | .inl _ => Gamma.gen
  | .inr (.inl _) => Elementary.gen 2
  | .inr (.inr _) => Elementary.gen 1

theorem localIsTwo (j : Index) : IsPGroup 2 (LocalGroup j) := by
  rcases j with _ | _ | _
  · exact Gamma.isTwo
  · exact Elementary.isTwo 2
  · exact Elementary.isTwo 1

theorem localGen_top (j : Index) :
    Subgroup.closure (Set.range (localGen j)) = ⊤ := by
  rcases j with _ | _ | _
  · exact Gamma.gen_top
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
  dyadic : ∀ i : Fin 2, Gamma.Detected (f (.inl i))
  tame : ∀ (i : Option (Fin 7)) x,
    f (.inr (.inl i)) x ∈ dimensionSubgroup (ZMod 2) P 2 → x = 1
  cyclic : ∀ (i : Unit) x,
    f (.inr (.inr i)) x ∈ dimensionSubgroup (ZMod 2) P 2 → x = 1

def allDirections (h : Detected f) (j : Index) : Fox.Directions (f j) (weight j) := by
  rcases j with i | i | i
  · exact Gamma.directions _ (h.dyadic i)
  · exact Elementary.directions (d := 2) _ (h.tame i)
  · exact Elementary.directions (d := 1) _ (h.cyclic i)

end UnitDistance.Octic.Short
