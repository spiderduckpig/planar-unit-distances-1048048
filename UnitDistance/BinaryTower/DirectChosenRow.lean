module

public import UnitDistance.BinaryTower.DirectSelectBasis

@[expose] public section

/-! Finish the cost comparison for a two-group given just the
independence of the prescribed directions in the first three weights. -/
namespace UnitDistance.BinaryTower.DirectGrowth
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open GroupAugmentation DirectCode ExtendField
open TenGrowth (k)
open BasisChange
noncomputable section

variable {K G U : Type} [Field K] [Algebra k K] [CharP K 2] [Group G] [Fintype G]
    [Ring U] [CharP U 2] {J : Finset ℕ} {a : ℕ → ℕ} {W : ℕ → AddSubgroup U}
    {x : ℕ → U} {u : U} {L f : ℕ} {C : Cut} {P : List Row} {t : ℚ}
    {b : ℕ → Vec K G} {Y : ℕ → ℕ → A K G}
    {D : Fox W (fun n => (rows K G (n+1)).toAddSubgroup) (A K G)}
    {T : Submodule k (SixGrowth.V G)}

theorem Test.chosen (test : Test C f P t) (ht : 0 ≤ t)
    (hG : IsPGroup 2 G)
    (p : Chart D (fun n => (power K G n).toAddSubgroup) x u L f)
    (e : MatchRows D x L f a J Y b)
    (he : ∀ j, Initial (Y j)) (hN : 2 ≤ Nat.card G)
    (hb : ∀ j ∈ J, b j ∈ rows K G (a j))
    (ι : ℕ → Fin f × ℕ) (hi : Set.InjOn ι J) (ha : ∀ i ∈ J, C.Accept (ι i).2 (a i))
    (hu : ∀ r ∈ T, liftVec K r ∈ rowSpace K (fun n => (power K G n).toAddSubgroup) b J)
    {M : ℕ} (hm : Nat.card G ≤ M) :
    SixGrowth.cost directPlan (SixGrowth.W G) T M ≤
      (t:ℝ) * SixGrowth.hilbert directPlan G M := by
  choose Z hZ hz using (fun j => (he j).complete hG)
  have e' : MatchRows D x L f a J Z b := by
    constructor
    intro i hi l hl
    obtain ⟨hj,h1,h2,h3⟩ := e.early i hi l hl
    exact ⟨hj,h1,h2,fun j hj' => (hZ _ _ hj').trans (h3 _ hj')⟩
  exact test.finite_group ht hG p e' inventory_first fee_first (fun j _ => hz j)
    (BasisChange.budget (he 0) hG hN) hb ι hi ha hu hm

end

end UnitDistance.BinaryTower.DirectGrowth
