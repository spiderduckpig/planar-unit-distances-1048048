module

public import UnitDistance.BinaryTower.DirectFrame

@[expose] public section

/-! Only the two tangent ranks for each rotated word of seven
successive inertia directions are needed. Assign a lift to every row,
using the first rotation as a spare for non-discounted slots. -/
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
    {b : ℕ → Vec K G}
    {D : Fox W (fun n => (rows K G (n+1)).toAddSubgroup) (A K G)}
    {T : Submodule k (SixGrowth.V G)}

theorem Test.ranks (test : Test C f P t) (ht : 0 ≤ t)
    (hG : IsPGroup 2 G)
    (p : Chart D (fun n => (power K G n).toAddSubgroup) x u L f)
    (e : ∀ i, available f i = true → ∀ l < f,
      slot f i l ∈ J ∧ a (slot f i l) = DirectCode.degree i ∧
      b (slot f i l) = baseRow D x L i l)
    (he : ∀ i, available f i = true → ∀ l < f, BasisChange.Independent (localBasis D x L f i l))
    (hN : 2 ≤ Nat.card G)
    (hb : ∀ j ∈ J, b j ∈ rows K G (a j))
    (ι : ℕ → Fin f × ℕ) (hi : Set.InjOn ι J) (ha : ∀ i ∈ J, C.Accept (ι i).2 (a i))
    (hu : ∀ r ∈ T, liftVec K r ∈ rowSpace K (fun n => (power K G n).toAddSubgroup) b J)
    {M : ℕ} (hm : Nat.card G ≤ M) :
    SixGrowth.cost directPlan (SixGrowth.W G) T M ≤
      (t:ℝ) * SixGrowth.hilbert directPlan G M := by
  have hf := p.dyad
  have hx (j : ℕ) : ∃ z : ℕ → A K G, Initial z ∧
      ∀ i, available f i = true → ∀ l < f, slot f i l = j →
        z = frame (localBasis D x L f i l) := by
    by_cases hh : ∃ i l, available f i = true ∧ l < f ∧ slot f i l = j
    · obtain ⟨i,l,hi,hl,rfl⟩ := hh
      refine ⟨_,start (fun _ => p.image.letters _) (he i hi l hl),?_⟩
      intro i' hi' l' hl' h
      rcases lt_trichotomy i' i with ht|rfl|ht
      · exact ((earlier_column (m:=l) hf hi' hi ht hl').ne h).elim
      · have : l'=l := Nat.add_left_cancel h
        rw [this]
        rfl
      · exact ((earlier_column (m:=l') hf hi hi' ht hl).ne h.symm).elim
    refine ⟨_,start (fun _ => p.image.letters _) (he 0 (available_zero p.dyad) 0 (by omega)),?_⟩
    exact fun i hi l hl h => (hh ⟨i,l,hi,hl,h⟩).elim
  choose Z hZ hr using hx
  have hmatch : MatchRows D x L f a J Z b := by
    constructor
    intro i hi l hl
    obtain ⟨hj,h1,h2⟩ := e i hi l hl
    exact ⟨hj,h1,h2,fun j _ => congrFun (hr _ _ hi _ hl rfl) j⟩
  exact test.chosen ht hG p hmatch hZ hN hb ι hi ha hu hm

end

end UnitDistance.BinaryTower.DirectGrowth
