module

public import UnitDistance.BinaryTower.CoinFiveFoxPost

@[expose] public section

/-! Descent of the full derivative to a cocycle modulo the label rows.
Its values on elements of the group can be read off from any lifts. -/
namespace UnitDistance.BinaryTower.Presentation.CoinFox
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

open GroupAugmentation
open DirectGrowth.ExtendField (Vec rows)
open DirectCode (Fox)
variable {M V I : Type} [Field M] [Algebra k M] [Group V]
open Cycling (Ext expand coeR expand_single D letters constraints equation)
variable {d n H : ℕ} {C : Cut}

theorem expand_onto {R S : Type} [Ring R] [Algebra k R] [Ring S] [Algebra k S]
    (q : R →ₐ[k] S) (hq : Function.Surjective q) :
    Function.Surjective (expand M q) := by
  intro y
  induction y using TensorProduct.inductionOn with
  | add a b ha hb =>
    obtain ⟨x,rfl⟩ := ha
    obtain ⟨y,rfl⟩ := hb
    exact ⟨x+y,map_add _ _ _⟩
  | tmul a b =>
    obtain ⟨x,rfl⟩ := hq b
    exact ⟨a • coeR M R x,by rw [map_smul,expand_single,Cycling.single]⟩

variable {G : Type} [Group G]
    (φ : Ext M (D d C n H) →ₐ[M] A M V)
    (f : T d n →ₗ[k] Vec M V)
    (hf : ∀ a b, f (a*b) = ev φ a • f b + augmentation M V (ev φ b) • f a)

include hf in
theorem cocycle (π : G →* Ext M (D d C n H))
    (hπ : ∀ g, augmentation M V (φ (π g)) = 1) :
    ∃ c : G → Vec M V ⧸ labels C H f,
      c 1 = 0 ∧ (∀ g h, c (g*h) = c g + φ (π g) • c h) ∧
      ∀ g x, expand M (drop d C n H) x = π g →
        c g = (labels C H f).mkQ (extend M f x) := by
  have surj := expand_onto (M:=M) _ (drop_onto d C n H)
  choose lift hlift using (show ∀ g, ∃ x, expand M (drop d C n H) x = π g from
    fun g => surj (π g))
  let q := (labels C H f).mkQ
  let c (g : G) := q (extend M f (lift g))
  have read (g : G) (x : Ext M (T d n)) (hx : expand M (drop d C n H) x = π g) :
      c g = q (extend M f x) := by
    apply sub_eq_zero.mp
    change q (extend M f (lift g)) - q (extend M f x) = 0
    rw [← map_sub,← map_sub]
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (labels_kernel φ f hf _ (by rw [map_sub,hlift,hx,sub_self]))
  have prod (g h : G) : c (g*h) = c g + φ (π g) • c h := by
    rw [read _ (lift g * lift h) (by rw [map_mul,hlift,hlift,map_mul]),
      labels_mul φ f hf,hlift,hlift,hπ,one_smul,map_add,map_smul]
    exact add_comm _ _
  refine ⟨c,?_,prod,read⟩
  have h := prod 1 1
  rw [one_mul,map_one,map_one,one_smul] at h
  exact (add_left_cancel (h.symm.trans (add_zero _).symm))

theorem normalized (ht : d+2 ≤ 12) (he : ∀ i, φ (coeR M _ (letters d C n H i)) ∈ power M V 1)
    (hn : power M V n = ⊥)
    (π : G →* Ext M (D d C n H)) (q : G →* V)
    (hπ : ∀ g, φ (π g) = GroupAugmentation.delta M (q g))
    (b : Fin (d+2) → Fin 12 → A M V)
    (g : Fin (d+2) → G) (x : Fin (d+2) → Ext M (T d n))
    (hx : ∀ i, expand M (drop d C n H) (x i) = π (g i))
    (hb : ∀ i, extend M (adjusted φ ht he hn b) (x i) = Pi.single (Fin.castLE ht i) 1) :
    let S := labels C H (CoinFive.Change.postFox ht b (initial φ ht he hn)).d
    ∃ c : G → Vec M V ⧸ S,
      c 1 = 0 ∧ (∀ a z, c (a*z) = c a + GroupAugmentation.delta M (q a) • c z) ∧
      ∀ i, c (g i) = S.mkQ (Pi.single (Fin.castLE ht i) 1) := by
  obtain ⟨c,h1,hm,hr⟩ := cocycle φ _ (adjusted_mul φ ht he hn b) π
    (fun a => by rw [hπ,augmentation_delta])
  refine ⟨c,h1,fun a z => ?_,fun i => ?_⟩
  · exact (hm a z).trans (congrArg (fun w : A M V => c a + w • c z) (hπ a))
  · exact (hr _ _ (hx i)).trans (congrArg _ (hb i))

open CoinFive.Change (post post_apply augmentationMatrix inverse)

theorem extend_adjusted (ht : d+2 ≤ 12)
    (he : ∀ i, φ (coeR M _ (letters d C n H i)) ∈ power M V 1)
    (hn : power M V n = ⊥) (b : Fin (d+2) → Fin 12 → A M V)
    (x : Ext M (T d n)) :
    extend M (adjusted φ ht he hn b) x = post ht b (extend M (deriv φ ht he hn) x) := by
  induction x using TensorProduct.inductionOn with
  | add a c ha hc => rw [map_add,map_add,map_add,ha,hc]
  | tmul c a =>
    rw [Cycling.single,map_smul,map_smul,map_smul,extend_coe,extend_coe]
    rfl

def matrix (ht : d+2 ≤ 12) (he : ∀ i, φ (coeR M _ (letters d C n H i)) ∈ power M V 1)
    (hn : power M V n = ⊥) (x : Fin (d+2) → Ext M (T d n)) (i j : Fin (d+2)) :=
  extend M (deriv φ ht he hn) (x i) (Fin.castLE ht j)

theorem normalize [Finite V] [CharP M 2] (hV : IsPGroup 2 V) (ht : d+2 ≤ 12)
    (he : ∀ i, φ (coeR M _ (letters d C n H i)) ∈ power M V 1)
    (hn : power M V n = ⊥) (x : Fin (d+2) → Ext M (T d n))
    (ha : IsUnit (augmentationMatrix (matrix φ ht he hn x))) :
    ∃ b : Fin (d+2) → Fin 12 → A M V, ∀ i,
      extend M (adjusted φ ht he hn b) (x i) = Pi.single (Fin.castLE ht i) 1 := by
  obtain ⟨b,hb⟩ := inverse hV _ ha
  refine ⟨b,fun i => ?_⟩
  funext l
  rw [extend_adjusted,post_apply,Pi.single_apply]
  simpa only [matrix,Fin.ext_iff,Fin.val_castLE] using hb i l

end
end UnitDistance.BinaryTower.Presentation.CoinFox
