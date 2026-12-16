module

public import UnitDistance.BinaryTower.CoinFiveFoxLabels

@[expose] public section

/-! Fox data and postcomposition for the crossed ring. -/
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

theorem vanish_power [Finite V] (hV : IsPGroup 2 V) (h : Nat.card V ≤ n) :
    power M V n = ⊥ := by
  apply bot_unique
  exact (power_antitone M V h).trans_eq (DirectGrowth.ExtendField.nilpotent hV)

def basis (M V : Type) [Field M] [Group V] (ht : d+2 ≤ 12) (i : Fin (d+2)) : Vec M V :=
  Pi.single (Fin.castLE ht i) 1

abbrev initial := fox (ev φ) (basis M V ht) he hn
abbrev deriv := delta (ev φ) (basis M V ht) he hn

theorem initial_y (i : Fin (d+2)) :
    (initial φ ht he hn).d (y d n i) = Pi.single (Fin.castLE ht i) 1 :=
  delta_Y _ _ _ _ i

theorem deriv_mul (a b : T d n) :
    deriv φ ht he hn (a*b) = ev φ a • deriv φ ht he hn b +
      augmentation M V (ev φ b) • deriv φ ht he hn a :=
  delta_mul _ _ _ _ a b

theorem deriv_kernel (x : Ext M (T d n)) (hx : expand M (drop d C n H) x = 0) :
    extend M (deriv φ ht he hn) x ∈ labels C H (initial φ ht he hn).d :=
  labels_kernel φ _ (deriv_mul φ ht he hn) x hx

variable (b : Fin (d+2) → Fin 12 → A M V)

def adjusted := ((post ht b).restrictScalars k).comp (deriv φ ht he hn)

theorem adjusted_apply (a : T d n) :
    adjusted φ ht he hn b a = (postFox ht b (initial φ ht he hn)).d a := rfl

theorem adjusted_mul (a c : T d n) :
    adjusted φ ht he hn b (a*c) = ev φ a • adjusted φ ht he hn b c +
      augmentation M V (ev φ c) • adjusted φ ht he hn b a := by
  change post ht b (deriv φ ht he hn (a*c)) = _
  rw [deriv_mul,map_add,post_smul,map_smul]
  rfl

theorem adjusted_kernel (x : Ext M (T d n)) (hx : expand M (drop d C n H) x = 0) :
    extend M (adjusted φ ht he hn b) x ∈ labels C H (postFox ht b (initial φ ht he hn)).d :=
  labels_kernel φ _ (adjusted_mul φ ht he hn b) x hx

end
end UnitDistance.BinaryTower.Presentation.CoinFox
