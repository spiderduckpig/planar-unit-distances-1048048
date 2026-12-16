module

public import UnitDistance.BinaryTower.CoinFiveFoxCocycle
public import UnitDistance.BinaryTower.DirectReprice

@[expose] public section

/-! Compare scalar and global cocycles on words. The induction
retains one binary vector realizing both cocycles. -/
namespace UnitDistance.BinaryTower.Presentation.CoinFox
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

open GroupAugmentation
open DirectGrowth (binaryRows allRows push push_mem)
open DirectGrowth.ExtendField (Vec liftVec includeK delta_map)
open scoped Classical
variable {M U G I : Type} [Field M] [Algebra k M] [Group U] [Group G]

def substVec (q : U →* G) (v : Fin 12 → SixGrowth.V G) : SixGrowth.V U →+ SixGrowth.V G where
  toFun x j := ∑ i, induced k U q (x i) * v i j
  map_zero' := by funext j; simp
  map_add' x y := by funext j; simp [add_mul,Finset.sum_add_distrib]

theorem subst_action (q : U →* G) (v : Fin 12 → SixGrowth.V G) (g : U) (x : SixGrowth.V U) :
    substVec q v (GroupAugmentation.delta k g • x) =
      GroupAugmentation.delta k (q g) • substVec q v x := by
  funext j
  change ∑ i, induced k U q (GroupAugmentation.delta k g * x i) * v i j =
    GroupAugmentation.delta k (q g) * ∑ i, induced k U q (x i) * v i j
  simp only [map_mul,induced_delta,Finset.mul_sum,mul_assoc]

def send (S : Submodule (A M U) (Vec M U)) : SixGrowth.V U →+ Vec M U ⧸ S where
  toFun x := S.mkQ (liftVec M x)
  map_zero' := by
    rw [show liftVec M (0 : SixGrowth.V U) = 0 by funext j; exact map_zero _,map_zero]
  map_add' x y := by
    rw [show liftVec M (x+y) = liftVec M x + liftVec M y by funext j; exact map_add _ _ _,map_add]

theorem send_action (S : Submodule (A M U) (Vec M U)) (g : U) (x : SixGrowth.V U) :
    send S (GroupAugmentation.delta k g • x) = GroupAugmentation.delta M g • send S x := by
  have he : liftVec M (GroupAugmentation.delta k g • x) =
      GroupAugmentation.delta M g • liftVec M x := by
    funext j
    change includeK M U (GroupAugmentation.delta k g * x j) =
      GroupAugmentation.delta M g * includeK M U (x j)
    rw [map_mul,delta_map]
  change S.mkQ (liftVec M _) = _ • S.mkQ (liftVec M _)
  rw [he,map_smul]

theorem common (q : U →* G) (v : Fin 12 → SixGrowth.V G)
    (S : Submodule (A M U) (Vec M U)) (s : FreeGroup I →* U)
    (c : FreeGroup I → Vec M U ⧸ S) (F : FreeGroup I → SixGrowth.V G)
    (hc : ∀ a b, c (a*b) = c a + GroupAugmentation.delta M (s a) • c b)
    (hF : ∀ a b, F (a*b) = F a + GroupAugmentation.delta k (q (s a)) • F b)
    (gen : ∀ i, ∃ x, c (FreeGroup.of i) = send S x ∧ F (FreeGroup.of i) = substVec q v x)
    (w : FreeGroup I) : ∃ x, c w = send S x ∧ F w = substVec q v x := by
  have c1 : c 1 = 0 := by
    have h := hc 1 1
    rw [one_mul,map_one,delta_one,one_smul] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have F1 : F 1 = 0 := by
    have h := hF 1 1
    rw [one_mul,map_one,map_one,delta_one,one_smul] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  induction w using FreeGroup.induction_on with
  | one => exact ⟨0,c1.trans (map_zero _).symm,F1.trans (map_zero _).symm⟩
  | of i => exact gen i
  | inv_of i hi =>
    obtain ⟨x,hx,hx'⟩ := hi
    refine ⟨-(GroupAugmentation.delta k (s (FreeGroup.of i)⁻¹) • x),?_,?_⟩
    · have h := hc (FreeGroup.of i)⁻¹ (FreeGroup.of i)
      rw [inv_mul_cancel,c1,hx] at h
      rw [map_neg,send_action]
      exact eq_neg_of_add_eq_zero_left h.symm
    · have h := hF (FreeGroup.of i)⁻¹ (FreeGroup.of i)
      rw [inv_mul_cancel,F1,hx'] at h
      rw [map_neg,subst_action]
      exact eq_neg_of_add_eq_zero_left h.symm
  | mul a b ha hb =>
    obtain ⟨x,hx,hx'⟩ := ha
    obtain ⟨y,hy,hy'⟩ := hb
    exact ⟨x + GroupAugmentation.delta k (s a) • y,
      by rw [hc,hx,hy,map_add,send_action], by rw [hF,hx',hy',map_add,subst_action]⟩

end
end UnitDistance.BinaryTower.Presentation.CoinFox
