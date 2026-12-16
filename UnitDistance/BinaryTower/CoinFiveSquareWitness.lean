module

public import UnitDistance.BinaryTower.CoinFiveDiagonalFox
public import UnitDistance.BinaryTower.DirectPairDual

@[expose] public section

/-! The local square witness supplies six independent columns
in the global row, using the character corresponding to each unit. -/
namespace UnitDistance.BinaryTower.ProfileDirect.MarkStage
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
set_option backward.privateInPublic true
noncomputable section

open DirectRelations.Eleven (Γ χ Presentation)
open UnitDistance.MixedTower.Groups (sourceGen)
open CoinFive.Cover
open GroupAugmentation
open SixGrowth (positive Character)
local notation "k" => ZMod 2

open Direct (H m dyad4 tableDigit)
open Direct.PairTest (squares of_squares)

def SquareWitness (N : Fin 9 → Fin 9 → k) : Prop :=
  ∃ (F K : Type) (_ : Field F) (_ : Field K) (_ : CharP K 2) (_ : Algebra k K)
      (x y : F) (e : F →+* K),
    H x = 0 ∧ y^2-y+m.ev x = 0 ∧ ((2:ℕ):F) = 0 ∧ dyad4.ev x = 0 ∧
    (fun i j => algebraMap k K (N i j)) ∈ squares e (fun i => (tableDigit i).ev x y)

def columns (i : ℕ) : Fin 12 := ⟨(i+1)%12,Nat.mod_lt _ (by decide)⟩

variable (ℓ : Fin 2 → Set Γ) (P : Presentation)
    {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]
    (q : Global ℓ →ₜ* G) (hq : Function.Surjective q)

theorem independent (c : Fin 9 → Character G)
    (hc : ∀ i g, (c i).val (q (quotient ℓ g)) = (χ g).toAdd (Fin.castAdd 2 i))
    (r : Source) (hr : P.π r = 1) (hd : (P.readDiag 5 r).central = 1)
    (hs : SquareWitness (matrix ℓ P q hq c r)) :
    SixGrowth.Independent ((fox ℓ P q hq).D r ∘ columns) 6 := by
  obtain ⟨F,K,_,_,_,_,x,y,e,hx,hy,hp,hd',hs⟩ := hs
  have h55 : matrix ℓ P q hq c r 5 5 = 1 :=
    (matrix_diag ℓ P q hq c hc 5 r).trans hd
  apply of_squares hx hy hp hd' _ (fun i _ => fox_positive ℓ P q hq r hr _) h55 hs
  intro i
  refine ⟨c i,?_⟩
  funext j
  fin_cases j <;> rfl

end
end UnitDistance.BinaryTower.ProfileDirect.MarkStage
