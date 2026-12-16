module

public import UnitDistance.BinaryTower.DirectPrimitive

@[expose] public section

/-! Actual homogeneous group directions are closed under squares.
This proves the pair conditions from spanning modulo the next power. -/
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

theorem square_direction (hx : x ∈ primitive K G n) : x*x ∈ primitive K G (n+n) := by
  let : CharP (A K G) 2 := charP_of_injective_algebraMap (algebraMap k (A K G)).injective 2
  have neg (a : A K G) : -a = a := neg_eq_of_add_eq_zero_left (Slope.twice _)
  induction hx using Submodule.span_induction with
  | zero => simp
  | add a b ha hb hu hv =>
    have he : (a+b)*(a+b)=a*a+b*b+(a*b-b*a) := by
      rw [sub_eq_add_neg,neg]
      noncomm_ring
    rw [he]
    exact Submodule.add_mem _ (Submodule.add_mem _ hu hv)
      (bracket_mem ha hb)
  | smul c a _ ha =>
    rw [smul_mul_assoc,mul_smul_comm]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ha)
  | mem z hz =>
    rcases hz with ⟨g,hg,rfl⟩|hz
    · have hh := square_mem k G hg
      rw [two_mul] at hh
      have he : (delta K g-1)*(delta K g-1)=delta K (g^2)-1 := by
        rw [sub_mul,mul_sub,one_mul,mul_one,delta_mul,← pow_two]
        simp only [sub_eq_add_neg,neg]
        rw [add_assoc,← add_assoc (delta K g),Slope.twice,zero_add]
      rw [he]
      exact atom hh
    have hh := mul_mem_add K G (power_succ_le K G n hz) hz
    exact deep hh

variable {w : ℕ → ℕ} {S : Finset ℕ} {z : ℕ → A K G}

theorem from_directions (hz : ∀ i ∈ S, z i ∈ primitive K G (w i))
    (hs : ∀ n, 0 < n → primitive K G n ≤ singletons z w S n ⊔ power K G (n+1))
    (hw : ∀ i ∈ S, 0 < w i) : Directions z w S where
  member _ hi := below (hz _ hi)
  tangent := tangent.trans (hs _ (by decide))
  bracket _ hi _ hj := hs _ (Nat.add_pos_left (hw _ hi) _) (bracket_mem (hz _ hi) (hz _ hj))
  square _ hi := hs _ (Nat.add_pos_left (hw _ hi) _) (square_direction (hz _ hi))

end BasisChange
end

end UnitDistance.BinaryTower.DirectGrowth
