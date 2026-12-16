module

public import UnitDistance.BinaryTower.CoinFiveFoxCocycle
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-! Linear readings of the derivative vanish on the full ideal
of constraints. A generator test therefore determines such a reading
on every lift of the represented algebra. -/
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

omit [Algebra k M] in
theorem test_zero {R S G : Type} [Ring R] [Algebra M R] [Ring S] [Algebra M S] [Group G]
    (q : R →ₐ[M] S) (hq : Function.Surjective q)
    (π : G →* S) (hspan : Submodule.span M (Set.range π) = ⊤)
    (g : I → G) (hg : Subgroup.closure (Set.range g) = ⊤)
    (x : I → R) (hx : ∀ i, q (x i) = π (g i))
    (f : R →ₗ[M] M) (ker : ∀ a, q a = 0 → f a = 0)
    (prod : ∀ a b u v, q a = π u → q b = π v → f (a*b) = f a + f b)
    (gen : ∀ i, f (x i) = 0) (z : R) : f z = 0 := by
  have h1 : f 1 = 0 := by
    have h := prod 1 1 1 1 (by simp) (by simp)
    rw [one_mul] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have eq {a b : R} (h : q a = q b) : f a = f b := by
    have he := ker (a-b) (by rw [map_sub,h,sub_self])
    rwa [map_sub,sub_eq_zero] at he
  have lift (u : G) : ∃ a, q a = π u ∧ f a = 0 := by
    have hu : u ∈ Subgroup.closure (Set.range g) := by rw [hg]; trivial
    induction hu using Subgroup.closure_induction with
    | mem u hu =>
      obtain ⟨i,rfl⟩ := hu
      exact ⟨_,hx i,gen i⟩
    | one => exact ⟨1,by simp,h1⟩
    | mul u v _ _ hu hv =>
      obtain ⟨a,ha,ha'⟩ := hu
      obtain ⟨b,hb,hb'⟩ := hv
      exact ⟨a*b,by rw [map_mul,ha,hb,map_mul],by rw [prod _ _ _ _ ha hb,ha',hb',zero_add]⟩
    | inv u _ hu =>
      obtain ⟨a,ha,ha'⟩ := hu
      obtain ⟨b,hb⟩ := hq (π u⁻¹)
      have h := eq (a:=a*b) (b:=1) (by rw [map_mul,ha,hb,← map_mul,mul_inv_cancel,map_one,map_one])
      rw [prod _ _ _ _ ha hb,ha',zero_add,h1] at h
      exact ⟨b,hb,h⟩
  have hle : ⊤ ≤ (LinearMap.ker f).map q.toLinearMap := by
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨u,rfl⟩
    obtain ⟨a,ha,ha'⟩ := lift u
    exact ⟨a,ha',ha⟩
  obtain ⟨a,ha,he⟩ := hle (show q z ∈ ⊤ from trivial)
  exact (eq he).symm.trans ha

def test (ht : d+2 ≤ 12) (z : Fin (d+2) → M) : Vec M V →ₗ[M] M :=
  ∑ j, z j • (augmentation M V).toLinearMap.comp (LinearMap.proj (Fin.castLE ht j))

omit [Algebra k M] in
theorem test_apply (ht : d+2 ≤ 12) (z : Fin (d+2) → M) (v : Vec M V) :
    test ht z v = ∑ j, augmentation M V (v (Fin.castLE ht j)) * z j := by
  simp only [test,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    AlgHom.toLinearMap_apply,LinearMap.proj_apply,smul_eq_mul,mul_comm]

omit [Algebra k M] in
theorem test_basis (ht : d+2 ≤ 12) (z : Fin (d+2) → M) (i : Fin (d+2)) :
    test ht z (basis M V ht i) = z i := by
  rw [test_apply,Finset.sum_eq_single i]
  · simp [basis]
  · intro j _ h
    have he : Fin.castLE ht j ≠ Fin.castLE ht i := fun e => h (Fin.ext (congrArg (fun a : Fin 12 => a.val) e))
    simp [basis,Pi.single_eq_of_ne he]
  · simp

omit [Algebra k M] in
theorem test_action (ht : d+2 ≤ 12) (z : Fin (d+2) → M) (a : A M V) (v : Vec M V) :
    test ht z (a • v) = augmentation M V a * test ht z v := by
  simp only [test_apply,Pi.smul_apply,smul_eq_mul,map_mul,Finset.mul_sum,mul_assoc]

open CoinFive.Change (post postFox post_smul)
variable (φ : Ext M (D d C n H) →ₐ[M] A M V)
    (ht : d+2 ≤ 12) (he : ∀ i, φ (coeR M _ (letters d C n H i)) ∈ power M V 1)
    (hn : power M V n = ⊥)

theorem test_labels (z : Fin (d+2) → M) (a : Vec M V)
    (ha : a ∈ labels C H (initial φ ht he hn).d) : test ht z a = 0 := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨s,j,m,h,rfl⟩ := ha
    have hx : equation d (y d n) H n s j m ∈ W (Fin (d+2)) n (1+1) :=
      down (y d n) (at_least_two h) (scale_depth (Cycling.orb_weight (y d n) H) s h)
    have hv := (initial φ ht he hn).order 1 _ hx
    rw [test_apply]
    apply Finset.sum_eq_zero
    intro i _
    have hq := hv (Fin.castLE ht i) trivial
    rw [show 1+1-1=1 by decide,power_one] at hq
    exact mul_eq_zero_of_left hq _
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add,hx,hy,zero_add]
  | smul c x _ hx => rw [test_action,hx,mul_zero]

open CoinFive.Change (augmentationMatrix)

theorem matrix_isUnit {G : Type} [Group G]
    (π : G →* Ext M (D d C n H))
    (hπ : ∀ g, augmentation M V (φ (π g)) = 1)
    (hspan : Submodule.span M (Set.range π) = ⊤)
    (g : Fin (d+2) → G) (hg : Subgroup.closure (Set.range g) = ⊤)
    (x : Fin (d+2) → Ext M (T d n))
    (hx : ∀ i, expand M (drop d C n H) (x i) = π (g i)) :
    IsUnit (augmentationMatrix (matrix φ ht he hn x)) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v huv
  let z := u-v
  have hz : (augmentationMatrix (matrix φ ht he hn x)).mulVec z = 0 := by
    unfold z
    rw [Matrix.mulVec_sub,huv,sub_self]
  let f := (test ht z).comp (extend M (deriv φ ht he hn))
  have hker : ∀ a, expand M (drop d C n H) a = 0 → f a = 0 :=
    fun a ha => test_labels φ ht he hn z _ (deriv_kernel φ ht he hn a ha)
  have hprod (a b : Ext M (T d n)) (r s : G)
      (hr : expand M (drop d C n H) a = π r) (hs : expand M (drop d C n H) b = π s) :
      f (a*b) = f a + f b := by
    dsimp only [f,LinearMap.comp_apply]
    rw [labels_mul φ _ (deriv_mul φ ht he hn),hr,hs,hπ,one_smul,map_add,test_action,hπ,one_mul]
    exact add_comm _ _
  have hgen (i : Fin (d+2)) : f (x i) = 0 := by
    rw [show f (x i) = _ from test_apply ht z (extend M (deriv φ ht he hn) (x i))]
    exact congrFun hz i
  apply sub_eq_zero.mp
  funext i
  have h := test_zero _ (expand_onto _ (drop_onto d C n H)) π hspan g hg x hx f hker hprod hgen
    (coeR M _ (y d n i))
  dsimp only [f,LinearMap.comp_apply] at h
  rw [extend_coe,show deriv φ ht he hn (y d n i) = basis M V ht i from
    delta_Y (ev φ) (basis M V ht) he hn i,test_basis] at h
  exact h

theorem normalized_of_span {G : Type} [Group G] [Finite V] [CharP M 2]
    (hV : IsPGroup 2 V) (π : G →* Ext M (D d C n H)) (q : G →* V)
    (hπ : ∀ g, φ (π g) = GroupAugmentation.delta M (q g))
    (hspan : Submodule.span M (Set.range π) = ⊤)
    (g : Fin (d+2) → G) (hg : Subgroup.closure (Set.range g) = ⊤) :
    ∃ b : Fin (d+2) → Fin 12 → A M V,
      let S := labels C H (postFox ht b (initial φ ht he hn)).d
      ∃ c : G → Vec M V ⧸ S, c 1 = 0 ∧
        (∀ a z, c (a*z) = c a + GroupAugmentation.delta M (q a) • c z) ∧
        ∀ i, c (g i) = S.mkQ (Pi.single (Fin.castLE ht i) 1) := by
  choose x hx using (show ∀ i, ∃ z, expand M (drop d C n H) z = π (g i) from
    fun _ => expand_onto _ (drop_onto d C n H) _)
  have ha := matrix_isUnit φ ht he hn π (fun a => by rw [hπ,augmentation_delta])
    hspan g hg x hx
  obtain ⟨b,hb⟩ := normalize φ hV ht he hn x ha
  exact ⟨b,normalized φ ht he hn π q hπ b g x hx hb⟩

end
end UnitDistance.BinaryTower.Presentation.CoinFox
