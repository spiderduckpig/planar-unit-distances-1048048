module

public import UnitDistance.MixedTower.Relations.Heisenberg

@[expose] public section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

/-!
# Vanishing on the other five places

One factor of the bilinear law vanishes on all local letters, so
the centre is a linear function of the base on their subgroup.
-/

noncomputable section
namespace UnitDistance.MixedTower.Relations
open Groups GroupAugmentation ClassTwo

def graph (i : Place) (a l : V →ₗ[F] F) (ha : a = left i ∨ a = right i) :
    Subgroup (H i) where
  carrier := {g | a g.base = 0 ∧ g.central = l g.base}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    have hv : law i g.base h.base = 0 := by
      rw [law_apply]
      rcases ha with rfl|rfl
      · rw [hg.1,zero_mul]
      · rw [hh.1,mul_zero]
    simp only [Set.mem_ofPred_eq,GroupModel.mul_base,GroupModel.mul_central,map_add,
      hg.1,hh.1,hg.2,hh.2,hv,add_zero,and_self]
  inv_mem' := by
    intro g hg
    have hv : law i g.base g.base = 0 := by
      rw [law_apply]
      rcases ha with rfl|rfl
      · rw [hg.1,zero_mul]
      · rw [hg.1,mul_zero]
    simp only [Set.mem_ofPred_eq,GroupModel.inv_base,GroupModel.inv_central,map_neg,
      hg.1,hg.2,hv,add_zero,neg_zero,and_self]

theorem off_diagonal {i j : Place} (hne : i ≠ j)
    (π : CompletedWords (Len j) →ₜ* H i)
    (hπ : ∀ k, (π (wordCompletion _ (FreeGroup.of k))).base = column j k)
    (w : CompletedWords (Len j)) (hw : (π w).base = 0) : (π w).central = 0 := by
  obtain ⟨a,ha,hk⟩ : ∃ a : V →ₗ[F] F, (a = left i ∨ a = right i) ∧
      ∀ k : Len j, a (column j k) = 0 := by
    rcases at_others i j hne with h|h
    · exact ⟨_,.inl rfl,h⟩
    · exact ⟨_,.inr rfl,h⟩
  let f (k : Len j) := π (wordCompletion _ (FreeGroup.of k))
  let l := interpolate j (fun k => (f k).central)
  let S := graph i a l ha
  have hs (k : Len j) : f k ∈ S := by
    change a (f k).base = 0 ∧ (f k).central = l (f k).base
    rw [show (f k).base = column j k from hπ k,hk]
    exact ⟨rfl,(interpolate_apply j (fun k => (f k).central) k).symm⟩
  let R := S.comap π.toMonoidHom
  have hcl : IsClosed (R : Set (CompletedWords (Len j))) :=
    (isClosed_discrete (S : Set (H i))).preimage (show Continuous π from π.continuous)
  have hf : (wordCompletion (Len j)).range ≤ R := by
    rintro _ ⟨z,rfl⟩
    induction z using FreeGroup.induction_on with
    | one => simpa only [map_one] using R.one_mem
    | of k => exact hs k
    | inv_of k => rw [map_inv]; exact R.inv_mem (hs k)
    | mul _ _ hu hv => rw [map_mul]; exact R.mul_mem hu hv
  have hr : w ∈ R := by
    apply closure_minimal (show Set.range (wordCompletion (Len j)) ⊆ (R : Set _) from hf) hcl
    exact ProfiniteGrp.ProfiniteCompletion.denseRange (GrpCat.of (FreeGroup (Len j))) w
  have he : (π w).central = l (π w).base := hr.2
  rw [he,hw,map_zero]

end UnitDistance.MixedTower.Relations
