module

public import UnitDistance.BinaryTower.CoinFiveStageRows
public import UnitDistance.BinaryTower.CoinFiveFoxPivot

@[expose] public section

/-! Produce the common normal generator and all required lifts
from the same comparison on local words. -/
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

open SixGrowth (V W cost cost_sup hilbert row)
open DirectGrowth (Rows A8 A10 tD directPlan)
variable (ℓ : Fin 2 → Set Γ) (P : Presentation)
    {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Fintype G]
    (q : Global ℓ →ₜ* G) (hq : Function.Surjective q)

    (c : Fin 9 → Character G)

open Direct (B)
open DirectRelations (Support)
open DirectRelations.Eleven (LocalGal res)
open UnitDistance.MixedTower.Relations (Generates has_basis)
open UnitDistance.Sqrt241.ProP
variable {I D : Type} [Group D] [Finite D] [TopologicalSpace D] [DiscreteTopology D]
    {M : ℕ} (j : Fin 2) (δ : LocalGal j →ₜ* D) (hd : IsPGroup 2 D)
    (hℓ : ℓ j ⊆ res j '' (δ.toMonoidHom.ker : Set (LocalGal j)))

include hd hℓ in
theorem local_of_words (x : I → LocalGal j) (hx : Generates x) (l : I → Source)
    (hl : ∀ i, P.π (l i) = res j (x i))
    (a : Submodule k (V G)) (ha : Presentation.Stable a)
    (hcost : SixGrowth.cost directPlan (W G) a M ≤
      (if j = 0 then (A8:ℝ) else (A10:ℝ)) * hilbert directPlan G M)
    (hw : ∀ z : CompletedWords I, δ (completionMap x z) = 1 →
      (fox ℓ P q hq).D (completionMap l z) ∈ a)
    (hs : ∀ z : CompletedWords I, δ (completionMap x z) = 1 →
      P.π (completionMap l z) = 1 → j = 0 →
      SquareWitness (matrix ℓ P q hq c (completionMap l z))) :
    Nonempty (LocalRows ℓ P q hq c M j) := by
  obtain ⟨w,hw₁,hw₂,hw₃,_⟩ := P.relation j x hx δ hd l hl
  refine ⟨⟨a,ha,hcost,?_,completionMap l w,hw₂,hw₃,hw w hw₁,hs w hw₁ hw₂⟩⟩
  intro g hg
  obtain ⟨σ,hσ,rfl⟩ := hℓ hg
  obtain ⟨z,hz₁,hz₂⟩ := hx.simultaneous (res j) δ (has_basis B Support) hd σ
  refine ⟨completionMap l z,?_,hw z (hz₂.trans hσ)⟩
  rw [completionMap_comp_continuous]
  simp only [hl]
  rwa [completionMap_comp_continuous] at hz₁

open UnitDistance.BinaryTower.Presentation.CoinFox (push_pivot)
open DirectGrowth (push binaryRows allRows stable_binary push_bound push_stable)
open DirectGrowth.ExtendField (Vec)

include hd hℓ in
theorem local_of_pivot {t : ℕ} (ht : t ≤ 12) (σ : LocalGal j)
    (hσ : δ σ = 1) (hσ' : P.π (sourceGen (Fin.natAdd 9 j)) = res j σ)
    (x : Fin t → LocalGal j) (hx : Generates (Fin.cons σ x : Fin (t+1) → LocalGal j))
    (l : Fin t → Source) (hl : ∀ i, P.π (l i) = res j (x i))
    {U K : Type} [Group U] [Fintype U] [Field K] [Algebra k K]
    (hu : IsPGroup 2 U) (hm : Nat.card U ≤ M) (hn : Nat.card G ≤ M)
    (s : D →* U) (q' : U →* G) (hq' : ∀ g, q (quotient ℓ (res j g)) = q' (s (δ g)))
    (S : Submodule (A K U) (Vec K U)) (Δ : D → Vec K U ⧸ S) (h1 : Δ 1 = 0)
    (hΔ : ∀ a b, Δ (a*b) = Δ a + delta K (s a) • Δ b)
    (hw : ∀ i, Δ (δ (x i)) = S.mkQ (Pi.single (Fin.castLE ht i) 1))
    (b : ℕ → Vec K U) (J : Finset ℕ) (hS : ∀ y ∈ S, y ∈ allRows b J)
    (hcost : SixGrowth.cost directPlan (W U) (binaryRows b J) M ≤
      (if j = 0 then (A8:ℝ) else (A10:ℝ)) * hilbert directPlan U M)
    (hs : ∀ r : Source, (fox ℓ P q hq).D r ∈
      push q' (UnitDistance.BinaryTower.Presentation.CoinFox.pad ((fox ℓ P q hq).D ∘ l)) (binaryRows b J) →
      j = 0 → SquareWitness (matrix ℓ P q hq c r)) :
    Nonempty (LocalRows ℓ P q hq c M j) := by
  let a := push q' (UnitDistance.BinaryTower.Presentation.CoinFox.pad ((fox ℓ P q hq).D ∘ l)) (binaryRows b J)
  let y : Fin (t+1) → Source := Fin.cons (sourceGen (Fin.natAdd 9 j)) l
  have hh : ∀ z : CompletedWords (Fin (t+1)), δ (completionMap (Fin.cons σ x) z) = 1 →
      (fox ℓ P q hq).D (completionMap y z) ∈ a :=
    push_pivot P j ht σ x _ l hσ' hl (fox ℓ P q hq) δ s q' hq' S Δ hΔ
      (by rw [hσ,h1]) (fox_pivot ℓ P q hq j) hw b J hS
  refine local_of_words ℓ P q hq c j δ hd hℓ _ hx y ?_ a (push_stable _ _ _)
    (push_bound directPlan q' _ hu (finite_two ℓ P q hq) hm hn (stable_binary b J) hcost)
    hh (fun z hz _ => hs _ (hh z hz))
  intro i
  cases i using Fin.cases with
  | zero => simpa [y] using hσ'
  | succ i => simpa [y] using hl i

end
end UnitDistance.BinaryTower.ProfileDirect.MarkStage
