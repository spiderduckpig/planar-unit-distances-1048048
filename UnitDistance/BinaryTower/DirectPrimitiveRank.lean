module

public import UnitDistance.BinaryTower.DirectPrimitiveSquare

@[expose] public section

/-! The number of directions needed at weight n is bounded by the
rank of the actual binary dimension subgroup layer. Extend representatives
of a binary basis and compare their projections. -/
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
open Module ExtendField

def grade (K G : Type) [Field K] [Group G] (n : ℕ) :=
  (primitive K G n).map (power K G (n+1)).mkQ

variable [Fintype G]

theorem grade_bound [hn : Fact (1 ≤ n)] :
    finrank K (grade K G n) ≤ layerRank G n := by
  let B := Module.finBasis k (LayerVector G n)
  let e := layerLinearEmbedding G n
  let p := (power k G (n+1)).mkQ
  let q := (power K G (n+1)).mkQ
  choose a ha using (fun i : Fin (layerRank G n) =>
    (power k G (n+1)).mkQ_surjective (e (B i)))
  let b := fun i => q (includeK K G (a i))
  let T := Submodule.span K (Set.range b)
  have he (v : LayerVector G n) : ∃ z, p z = e v ∧ q (includeK K G z) ∈ T := by
    have hv : v ∈ Submodule.span k (Set.range B) := by rw [B.span_eq]; trivial
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i,rfl⟩ := hv
      exact ⟨a i,ha i,Submodule.subset_span ⟨i,rfl⟩⟩
    | zero => exact ⟨0,by simp,by simp⟩
    | add v w _ _ hv hw =>
      obtain ⟨z,hz,hz'⟩ := hv
      obtain ⟨u,hu,hu'⟩ := hw
      exact ⟨z+u,by rw [map_add,hz,hu,map_add],by rw [map_add,map_add]; exact T.add_mem hz' hu'⟩
    | smul c v _ hv =>
      rcases (by decide : ∀ c : k, c=0 ∨ c=1) c with rfl|rfl
      · rw [zero_smul]; exact ⟨0,by simp,by simp⟩
      rwa [one_smul]
  have hs : grade K G n ≤ T := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ (⟨g,hg,rfl⟩|hz)
    · let v : LayerVector G n := Additive.ofMul
        ((QuotientGroup.mk' (layerDenominator k G n)) ⟨g,hg⟩)
      obtain ⟨z,hz,hz'⟩ := he v
      have hv : e v = p (delta k g-1) := rfl
      have hm : delta k g-1-z ∈ power k G (n+1) := by
        apply (Submodule.Quotient.mk_eq_zero _).mp
        change p _ = 0
        rw [map_sub,hz,hv,sub_self]
      have hi : q (includeK K G (delta k g-1-z)) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (lift_mem hm)
      rw [map_sub (includeK K G),map_sub (includeK K G),delta_map,map_one,map_sub q,sub_eq_zero] at hi
      change q (delta K g-1) ∈ T
      rwa [hi]
    · rename_i z
      change q z ∈ T
      rw [show q z = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hz]
      exact T.zero_mem
  have ht := (Submodule.finrank_mono hs).trans (finrank_range_le_card b)
  rwa [Fintype.card_fin] at ht

theorem total_grade (h : IsPGroup 2 G) :
    2^(∑ i ∈ Finset.range (Nat.card G), finrank K (grade K G (i+1))) ≤ Nat.card G := by
  conv => rhs; rw [card_eq_two_pow_sum_layerRanks G h]
  apply Nat.pow_le_pow_right (by decide)
  apply Finset.sum_le_sum
  intro i _
  let : Fact (1 ≤ i+1) := ⟨by omega⟩
  exact grade_bound

end BasisChange
end

end UnitDistance.BinaryTower.DirectGrowth
