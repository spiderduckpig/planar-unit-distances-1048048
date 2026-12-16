module

public import UnitDistance.BinaryTower.CoinFiveStageData
public import UnitDistance.BinaryTower.CoinFiveArithmetic
public import UnitDistance.BinaryTower.StripStableLocal
public import UnitDistance.BinaryTower.TransportThrough

@[expose] public section

/-! The data required at a single dyad. The choice of local kernel
is independent of the other dyad, and the row budget can be used at
any larger common size. -/
namespace UnitDistance.BinaryTower.ProfileDirect.MarkStage
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
set_option backward.privateInPublic true
noncomputable section

open Direct (B)
open DirectRelations (SmallAdic Adic LocalClosure)
open DirectRelations.Eleven (LocalGal res Γ χ Presentation)
open UnitDistance.MixedTower.Groups (sourceGen)
open UnitDistance.MixedTower.Relations (Generates)
open CoinFive.Cover (level)
open SixGrowth (Character)
open scoped UnitDistance.BinaryTower.DirectRelations

structure LocalStage (k : ℕ) (j : Fin 2) (d : ℕ) (D : Type) [Group D] [TopologicalSpace D]
    (δ : LocalGal j →ₜ* D) (R : ℕ) : Prop where
  through : UnitDistance.BinaryTower.Ramification.Compare.Transport.Through δ.toMonoidHom (cap j)
  stable : ∀ (g : Gal(LocalClosure j/SmallAdic j)) (x : LocalGal j), x ∈ δ.toMonoidHom.ker →
    UnitDistance.MixedTower.Local.action (SmallAdic j) (Adic j) (LocalClosure j) g x ∈
      δ.toMonoidHom.ker
  signs : ∀ x ∈ δ.toMonoidHom.ker, ∀ i : Fin 9, (χ (res j x)).toAdd (Fin.castAdd 2 i) = 0
  rows : ∀ (ℓ : Fin 2 → Set Γ) (_ : ℓ j = res j '' (δ.toMonoidHom.ker : Set (LocalGal j)))
      (P : Presentation) (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G]
      [Fintype G] (q : Global ℓ →ₜ* G) (hq : Function.Surjective q) (c : Fin 9 → Character G),
      q.toMonoidHom.ker = level (Global ℓ) (k+1) →
      (∀ i g, (c i).val (q (quotient ℓ g)) = (χ g).toAdd (Fin.castAdd 2 i)) →
      ∀ M, R ≤ M → Nat.card G ≤ M → ∀ σ, δ σ = 1 →
        P.π (sourceGen (Fin.natAdd 9 j)) = res j σ →
        ∀ x : Fin (d+2) → LocalGal j, Generates (Fin.cons σ x : Fin (d+2+1) → LocalGal j) →
          Nonempty (LocalRows ℓ P q hq c M j) ∧
          (j = 0 → ∀ v : Fin 9 → G, Subgroup.closure (Set.range v) = ⊤ →
            CoinFive.DualUnits c v → Nonempty (CoinFive.Rows v 8))

def HasLocalStage (k : ℕ) (j : Fin 2) (d : ℕ) : Prop :=
  ∃ (D : Type) (_ : Group D) (_ : TopologicalSpace D) (δ : LocalGal j →ₜ* D) (R : ℕ),
    LocalStage k j d D δ R

end
end UnitDistance.BinaryTower.ProfileDirect.MarkStage
