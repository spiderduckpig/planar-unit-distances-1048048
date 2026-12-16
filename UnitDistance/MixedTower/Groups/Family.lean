module

public import UnitDistance.MixedTower.Local.Presentation
public import UnitDistance.Octic.Group.Elementary
public import UnitDistance.GroupAugmentationCompletedGeneratorLifts
public import Mathlib.Tactic.FinCases

@[expose] public section
set_option autoImplicit false

/-!
# Eleven local factors for the mixed tower

There are four dyadic factors, three elementary tame pairs and four
involutions. The global generators are ordered in the dual Kummer basis.
-/

noncomputable section
namespace UnitDistance.MixedTower.Groups
open GroupAugmentation Octic

abbrev Letters := Fin 11
abbrev V := Letters → ZMod 2
abbrev Index := Fin 4 ⊕ Fin 3 ⊕ Fin 4

abbrev dy (i : Fin 4) : Index := .inl i
abbrev tame (i : Fin 3) : Index := .inr (.inl i)
abbrev seven (i : Fin 4) : Index := .inr (.inr i)
abbrev omitted := tame 1

def arity : Index → ℕ
  | .inl _ => 4
  | .inr (.inl _) => 2
  | .inr (.inr _) => 1

def label : ∀ j : Index, Fin (arity j) → ℕ
  | .inl i => ![![1543,1135,1760,1889],![935,1835,32,1714],
      ![1479,444,64,1666],![1639,1848,128,337]] i
  | .inr (.inl i) => ![![256,496],![512,1629],![1024,717]] i
  | .inr (.inr i) => fun _ => ![2019,1172,500,1155] i

def bits (n : ℕ) : V := fun i => if n.testBit i.val then 1 else 0

/-- The elementary labels whose tensor squares survive the quadratic relations. -/
def squareTest (n : ℕ) : Bool :=
  decide (n < 2048) && !([0,32,64,128,240,256,444,496,500,508,512,655,717,1024,
    1117,1135,1155,1172,1629,1741,1760,1803,1835,1848,1976,2019] : List ℕ).contains n

def quaternion : Fin 4 → Bool := ![true,false,true,false]

def rank : Index → ℕ
  | .inl i => if quaternion i then 13 else 11
  | .inr (.inl _) => 2
  | .inr (.inr _) => 1

def weights : (q : Bool) → Fin (if q then 13 else 11) → ℕ
  | true => ![1,1,1,1,2,2,2,2,3,3,4,4,4]
  | false => ![1,1,1,1,2,2,2,2,3,4,4]

def weight : (j : Index) → Fin (rank j) → ℕ
  | .inl i => weights (quaternion i)
  | .inr (.inl _) => fun _ => 1
  | .inr (.inr _) => fun _ => 1

structure Dyadics where
  G : Fin 4 → Type
  group : ∀ i, Group (G i)
  data : ∀ i, @Local.Presentation (quaternion i) (G i) (group i)

attribute [instance] Dyadics.group

variable (A : Dyadics)

def LocalGroup : Index → Type
  | .inl i => A.G i
  | .inr (.inl _) => Elementary.D 2
  | .inr (.inr _) => Elementary.D 1

instance localGroup (j : Index) : Group (LocalGroup A j) := by
  rcases j with i | i | i <;> dsimp [LocalGroup] <;> infer_instance

instance localFinite (j : Index) : Finite (LocalGroup A j) := by
  rcases j with i | i | i
  · apply Nat.finite_of_card_ne_zero
    change Nat.card (A.G i) ≠ 0
    rw [(A.data i).card]; split <;> decide
  · exact inferInstanceAs (Finite (Elementary.D 2))
  · exact inferInstanceAs (Finite (Elementary.D 1))

def localGen : ∀ j : Index, Fin (arity j) → LocalGroup A j
  | .inl i => ![(A.data i).a,(A.data i).b,(A.data i).c,(A.data i).f]
  | .inr (.inl _) => Elementary.gen 2
  | .inr (.inr _) => Elementary.gen 1

theorem localIsTwo (j : Index) : IsPGroup 2 (LocalGroup A j) := by
  rcases j with i | i | i
  · apply IsPGroup.of_card (n := rank (dy i))
    change Nat.card (A.G i) = _
    rw [(A.data i).card]
    fin_cases i <;> rfl
  · exact Elementary.isTwo 2
  · exact Elementary.isTwo 1

theorem localGen_top (j : Index) :
    Subgroup.closure (Set.range (localGen A j)) = ⊤ := by
  rcases j with i | i | i
  · exact (A.data i).gen
  · exact Elementary.gen_top 2
  · exact Elementary.gen_top 1

abbrev SourceWords := CompletedWords Letters
abbrev Lifts := ∀ j : Index, Fin (arity j) → SourceWords

def localRelations (j : Index) : Set (CompletedWords (Fin (arity j))) :=
  {s | completedWordEvaluation (LocalGroup A j) (localGen A j) s = 1}

def relations (lifts : Lifts) : Set SourceWords :=
  completedGeneratorRelationFamily (fun j => Fin (arity j)) lifts (localRelations A)

def Detected {P : Type} [Group P] (f : ∀ j : Index, LocalGroup A j →* P) : Prop :=
  ∀ j, Nonempty (Fox.Directions (f j) (weight j))

end UnitDistance.MixedTower.Groups
