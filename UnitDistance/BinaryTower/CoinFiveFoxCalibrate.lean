module

public import UnitDistance.BinaryTower.CoinFiveFoxDual
public import UnitDistance.BinaryTower.CoinFiveReadings

@[expose] public section

/-! Read any local character from the normalized derivative. The
two readings agree on generating group elements and therefore on
the whole scalar extension by linearity. -/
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
open CoinFive.Change (post postFox post_smul)
variable (φ : Ext M (D d C n H) →ₐ[M] A M V)
    (ht : d+2 ≤ 12) (he : ∀ i, φ (coeR M _ (letters d C n H i)) ∈ power M V 1)
    (hn : power M V n = ⊥)
open CoinFive (reading reading_delta)
open SixGrowth (Character)
variable {G : Type} [Group G]

theorem letters_power (i : Fin (d+2)) :
    φ (coeR M _ (letters d C n H i)) ∈ power M V 1 := by
  have hw (r : ℕ) : letters d C n H i ^ r ∈ Cycling.F d C n H r := by
    induction r with
    | zero => rw [pow_zero]; exact unit _
    | succ r ih => rw [pow_succ]; exact mul ih (letter _ i)
  have hz := hw (n+1)
  rw [Cycling.terminal,Submodule.mem_bot] at hz
  rw [power_one,LinearMap.mem_ker,AlgHom.toLinearMap_apply]
  apply eq_zero_of_pow_eq_zero (n:=n+1)
  rw [← map_pow,← map_pow,← map_pow,hz,map_zero,map_zero,map_zero]

theorem post_labels_zero (b : Fin (d+2) → Fin 12 → A M V)
    (z : Fin (d+2) → M) (a : Vec M V)
    (ha : a ∈ labels C H (postFox ht b (initial φ ht he hn)).d) : test ht z a = 0 := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨s,j,m,h,rfl⟩ := ha
    have hx : equation d (y d n) H n s j m ∈ W (Fin (d+2)) n (1+1) :=
      down (y d n) (at_least_two h) (scale_depth (Cycling.orb_weight (y d n) H) s h)
    have hv := (postFox ht b (initial φ ht he hn)).order 1 _ hx
    rw [test_apply]
    apply Finset.sum_eq_zero
    intro i _
    have hq := hv (Fin.castLE ht i) trivial
    rw [show 1+1-1=1 by decide,power_one] at hq
    exact mul_eq_zero_of_left hq _
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add,hx,hy,zero_add]
  | smul c x _ hx => rw [test_action,hx,mul_zero]

variable (π : G →* Ext M (D d C n H)) (q : G →* V)
    (hπ : ∀ g, φ (π g) = GroupAugmentation.delta M (q g))
    (hspan : Submodule.span M (Set.range π) = ⊤)
    (g : Fin (d+2) → G) (hg : Subgroup.closure (Set.range g) = ⊤)

include hπ hspan hg in
theorem calibration
    (x : Fin (d+2) → Ext M (T d n))
    (hx : ∀ i, expand M (drop d C n H) (x i) = π (g i))
    (b : Fin (d+2) → Fin 12 → A M V)
    (hb : ∀ i, extend M (adjusted φ ht he hn b) (x i) = Pi.single (Fin.castLE ht i) 1) :
    ∀ (χ : Character V) (a : T d n),
          reading χ (ev φ a) = ∑ t : Fin (d+2),
            augmentation M V (adjusted φ ht he hn b a (Fin.castLE ht t)) *
              algebraMap k M (χ.val (q (g t))) := by
  intro χ a
  let z := fun i => algebraMap k M (χ.val (q (g i)))
  let E := expand M (drop d C n H)
  let f := (reading χ).comp (φ.comp E).toLinearMap -
    (test ht z).comp (extend M (adjusted φ ht he hn b))
  have show_f (w : Ext M (T d n)) : f w =
      reading χ (φ (expand M (drop d C n H) w)) -
        test ht z (extend M (adjusted φ ht he hn b) w) := rfl
  have hk (w : Ext M (T d n)) (hw : E w = 0) : f w = 0 := by
    unfold E at hw
    rw [show_f,hw,map_zero,map_zero,post_labels_zero φ ht he hn b z _ (adjusted_kernel φ ht he hn b w hw),
      sub_zero]
  have hm (u v : Ext M (T d n)) (r s : G) (hr : E u = π r) (hs : E v = π s) :
      f (u*v) = f u + f v := by
    unfold E at hr hs
    rw [show_f,show_f,show_f,labels_mul φ _ (adjusted_mul φ ht he hn b),map_mul,hr,hs,
      ← map_mul,hπ,hπ,hπ,reading_delta,reading_delta,reading_delta,map_mul,χ.add,map_add,
      augmentation_delta,one_smul,map_add,test_action,augmentation_delta,one_mul]
    abel
  have hg' (i : Fin (d+2)) : f (x i) = 0 := by
    have h : extend M (adjusted φ ht he hn b) (x i) = basis M V ht i := hb i
    rw [show_f,hx,hπ,reading_delta,h,test_basis]
    exact sub_self _
  have h := test_zero E (expand_onto _ (drop_onto d C n H)) π hspan g hg x hx f hk hm hg'
    (coeR M _ a)
  rw [show_f,extend_coe,expand_single,test_apply,sub_eq_zero] at h
  exact h

theorem calibrated [Finite V] [CharP M 2] (hV : IsPGroup 2 V)
    (π : G →* Ext M (D d C n H)) (q : G →* V)
    (hπ : ∀ g, φ (π g) = GroupAugmentation.delta M (q g))
    (hspan : Submodule.span M (Set.range π) = ⊤)
    (g : Fin (d+2) → G) (hg : Subgroup.closure (Set.range g) = ⊤) :
    ∃ b : Fin (d+2) → Fin 12 → A M V,
      let S := labels C H (postFox ht b (initial φ ht he hn)).d
      ∃ c : G → Vec M V ⧸ S, c 1 = 0 ∧
        (∀ a z, c (a*z) = c a + GroupAugmentation.delta M (q a) • c z) ∧
        (∀ i, c (g i) = S.mkQ (Pi.single (Fin.castLE ht i) 1)) ∧
        ∀ (χ : Character V) (a : T d n),
          reading χ (ev φ a) = ∑ t : Fin (d+2),
            augmentation M V (adjusted φ ht he hn b a (Fin.castLE ht t)) *
              algebraMap k M (χ.val (q (g t))) := by
  choose x hx using (show ∀ i, ∃ w, expand M (drop d C n H) w = π (g i) from
    fun _ => expand_onto _ (drop_onto d C n H) _)
  have ha := matrix_isUnit φ ht he hn π (fun a => by rw [hπ,augmentation_delta])
    hspan g hg x hx
  obtain ⟨b,hb⟩ := normalize φ hV ht he hn x ha
  obtain ⟨c,h1,hm,hw⟩ := normalized φ ht he hn π q hπ b g x hx hb
  exact ⟨b,c,h1,hm,hw,calibration φ ht he hn π q hπ hspan g hg x hx b hb⟩

end
end UnitDistance.BinaryTower.Presentation.CoinFox
