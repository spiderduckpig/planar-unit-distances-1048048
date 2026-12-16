module

public import UnitDistance.BinaryTower.CoinFiveCoverSelect
public import UnitDistance.BinaryTower.MarkStageSource

@[expose] public section

/-! At the selected pair of truncations the global stage already
factors through the smaller local quotient. -/
namespace UnitDistance.BinaryTower.ProfileDirect.MarkStage
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
set_option backward.privateInPublic true
noncomputable section

open CoinFive.Cover
open DirectRelations.Eleven (Γ)
open DirectRelations.Eleven (LocalGal res)
variable {G H : Type} [Group G] [TopologicalSpace G] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [DiscreteTopology H]

theorem stage_factor (ℓ : Fin 2 → Set Γ) {k : ℕ} (q : Global ℓ →ₜ* G)
    (hq : q.toMonoidHom.ker = level (Global ℓ) (k+1))
    (j : Fin 2) (p : LocalGal j →ₜ* H) (hp : Function.Surjective p)
    (K N : Subgroup H) [K.Normal]
    (hKN : K ≤ N ⊔ level H (k+1))
    (hl : ∀ x, p x ∈ N → res j x ∈ ℓ j) :
    ∃ q' : (H ⧸ K) →* G, ∀ x, q (quotient ℓ (res j x)) = q' (QuotientGroup.mk' K (p x)) := by
  have hsub : res j '' (p.toMonoidHom.ker : Set (LocalGal j)) ⊆ ℓ j := by
    rintro _ ⟨x,hx,rfl⟩
    exact hl x (by rw [show p x = 1 from hx]; exact N.one_mem)
  obtain ⟨t,ht⟩ := local_factor ℓ markedFrob j (res j).toMonoidHom p.toMonoidHom hp hsub
  let g := (q.comp t).toMonoidHom
  have hn : N ≤ g.ker := by
    intro y hy
    obtain ⟨x,rfl⟩ := hp y
    change q (t (p x)) = 1
    rw [show t (p x) = quotient ℓ (res j x) from ht x,project_local ℓ markedFrob j (hl x hy),map_one]
  have hd : level H (k+1) ≤ g.ker := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := level_lift p hp hy
    change q (t (p x)) = 1
    rw [show t (p x) = quotient ℓ (res j x) from ht x]
    change quotient ℓ (res j x) ∈ q.toMonoidHom.ker
    rw [hq]
    exact level_map (quotient ℓ) (level_map (res j) hx)
  refine ⟨QuotientGroup.lift K g (hKN.trans (sup_le hn hd)),fun x => ?_⟩
  exact congrArg q (ht x).symm

end
end UnitDistance.BinaryTower.ProfileDirect.MarkStage
