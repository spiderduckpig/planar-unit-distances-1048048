module

public import UnitDistance.BinaryTower.DirectWeightProduct

@[expose] public section

/-! The local cost bound on the actual group algebra of a finite
2-group. It suffices to span each tangent layer, close under graded
brackets and squares, and use at most log₂ of the group order directions. -/
namespace UnitDistance.BinaryTower.DirectGrowth
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open GroupAugmentation DirectCode ExtendField
open TenGrowth (k)
open BasisChange
noncomputable section

variable {K G U : Type} [Field K] [Algebra k K] [CharP K 2] [Group G] [Fintype G]
    [Ring U] [CharP U 2] {S J : Finset ℕ} {w a : ℕ → ℕ} {W : ℕ → AddSubgroup U}
    {x : ℕ → U} {u : U} {L f : ℕ} {C : Cut} {P : List Row} {t : ℚ}
    {b : ℕ → Vec K G} {Y : ℕ → ℕ → A K G}
    {D : Fox W (fun n => (rows K G (n+1)).toAddSubgroup) (A K G)}
    {T : Submodule k (SixGrowth.V G)}

theorem Test.finite_group (test : Test C f P t) (ht : 0 ≤ t)
    (hG : IsPGroup 2 G)
    (p : Chart D (fun n => (power K G n).toAddSubgroup) x u L f)
    (e : MatchRows D x L f a J Y b)
    (hs : Finset.range 55 ⊆ S) (hw : ∀ i < 55, w i = directPlan.degree i)
    (hy : ∀ j ∈ J, Directions (Y j) w S) (hc : 2^S.card ≤ Nat.card G)
    (hb : ∀ j ∈ J, b j ∈ rows K G (a j))
    (ι : ℕ → Fin f × ℕ) (hi : Set.InjOn ι J) (ha : ∀ i ∈ J, C.Accept (ι i).2 (a i))
    (hu : ∀ r ∈ T, liftVec K r ∈ rowSpace K (fun n => (power K G n).toAddSubgroup) b J)
    {M : ℕ} (hm : Nat.card G ≤ M) :
    SixGrowth.cost directPlan (SixGrowth.W G) T M ≤
      (t:ℝ) * SixGrowth.hilbert directPlan G M := by
  letI : CharP (A K G) 2 := charP_of_injective_algebraMap (algebraMap K (A K G)).injective 2
  have hz : ∀ j ∈ J, Ladder K (fun n => (power K G n).toAddSubgroup) (Y j) w S :=
    fun j hj => ladder (nilpotent hG) (hy j hj)
  have hv : Antitone (SixGrowth.W G) :=
    fun m n hn z h i hi => power_antitone k G hn (h i hi)
  have hh := test.bound p e hs hw hz row_anti (fun _ => le_rfl)
    row_mul hb ι hi ha hv dual hu M
  have hf := p.dyad
  have hj := (e.early 0 (available_zero p.dyad) 0 (by omega)).1
  exact hh.trans (mul_le_mul_of_nonneg_left (total_limited directPlan hG (hz _ hj) hc hm)
    ((Rat.cast_nonneg (K:=ℝ)).mpr ht))

end

end UnitDistance.BinaryTower.DirectGrowth
