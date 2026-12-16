module

public import UnitDistance.BinaryTower.DirectChosenRow

@[expose] public section

/-! All bracket lifts are primitive. Only independence in weights one
through four needs to be tested on the actual tangent vectors. -/
namespace UnitDistance.BinaryTower.DirectGrowth
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open GroupAugmentation
open TenGrowth (k)
noncomputable section
namespace BasisChange

variable {K G : Type} [Field K] [Group G] [Algebra k K] 
    {m n : ℕ} {x y : A K G}
open Finset Module

variable {y : ℕ → A K G}
open DirectCode DirectCode.Symbols

def frame (r : ℕ → A K G) (i : ℕ) := atomLie r (factor i)

theorem lie_mem (h : ∀ i, y i ∈ power K G 1) (w : Word) :
    lie y w ∈ primitive K G w.length := by
  match w with
  | [] => simp [lie]
  | [a] => exact tangent (h a)
  | a::b::t =>
    rw [lie,List.length_cons,add_comm]
    exact bracket_mem (tangent (h a)) (lie_mem h (b::t))

theorem atom_mem (h : ∀ i, y i ∈ power K G 1) (w : Word) :
    atomLie y w ∈ primitive K G w.length := by
  unfold atomLie
  split
  next hw =>
    have hs := square_direction (lie_mem h (w.take 2))
    rw [squareSize hw] at hs
    exact hs
  exact lie_mem h w

def Independent (y : ℕ → A K G) : Prop :=
  LinearIndependent K (project (frame y) 1) ∧
  LinearIndependent K (project (frame y) 2) ∧
  LinearIndependent K (project (frame y) 3) ∧
  LinearIndependent K (project (frame y) 4)

theorem start (h : ∀ i, y i ∈ power K G 1) (hr : Independent y) :
    Initial (frame y) := by
  constructor
  · intro i hi
    rw [← factor_degree _ hi]
    exact atom_mem h _
  intro n
  by_cases h1 : n = 1
  · subst n
    exact hr.1
  by_cases h2 : n = 2
  · subst n
    exact hr.2.1
  by_cases h3 : n = 3
  · subst n
    exact hr.2.2.1
  by_cases h4 : n = 4
  · subst n
    exact hr.2.2.2
  have : IsEmpty ↥(block n) := by
    constructor
    intro i
    obtain ⟨hi,hd⟩ := mem_filter.mp i.property
    rw [Plan.degree] at hd
    split_ifs at hd <;> omega
  exact linearIndependent_empty_type

end BasisChange
end

end UnitDistance.BinaryTower.DirectGrowth
