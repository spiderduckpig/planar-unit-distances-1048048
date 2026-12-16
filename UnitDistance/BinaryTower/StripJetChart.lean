module

public import UnitDistance.BinaryTower.CoinFiveFoxPost
public import UnitDistance.BinaryTower.DirectEstimate
public import UnitDistance.BinaryTower.CyclingCompare

/-! The clock in the crossed algebra acts on the left by its inverse.
This gives the chart for the Fox derivative before and after a change
of coordinates on its target. -/

@[expose] public section

namespace UnitDistance.BinaryTower.Presentation.CoinFox
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000

open scoped TensorProduct Classical
open Slope Slope.Weights Module Finset
noncomputable section

open GroupAugmentation
open DirectCode (Chart available)
open Cycling (Space D letters orbit alphabet clock coeR)
open CoinFive.Change (postFox post_chart)
variable {M V : Type} [Field M] [Algebra k M] [Group V]
    {d n r : ℕ} {C : Cut}

theorem allowed_slot {f i : ℕ} (hl : DirectGrowth.labels C f = true)
    (ha : available f i = true) (hn : 10 ≤ n) :
    Presentation.label C n (DirectCode.Wide.datum i).1 (DirectCode.Wide.datum i).2 := by
  have hi : i < 15 := by
    simp only [available,decide_eq_true_eq] at ha
    exact ha.2.1
  have hm := List.all_eq_true.mp hl i (List.mem_range.mpr hi)
  simp only [ha,Bool.not_true,Bool.false_or,decide_eq_true_eq] at hm
  rcases hm with h|⟨h₁,h₂,h₃,h₄,h₅⟩
  · exact .inl h
  · exact .inr ⟨h₁,h₂,h₃,h₄,h₅.trans hn⟩

theorem clock_unit {R : Type} [Ring R] {F : ℕ → AddSubgroup R} {x : ℕ → R}
    (g : Weights F x) {u : R} (h : u - 1 ∈ F 1) (m : ℕ) : u^m - 1 ∈ F 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hh := (F 1).add_mem ((F 1).add_mem
      (g.anti (by decide : 1 ≤ 1+1) (g.mul ih h)) ih) h
    rw [mul_sub,sub_mul,one_mul,mul_one,sub_add_cancel,sub_add_sub_cancel,← pow_succ] at hh
    exact hh

theorem inverse_shift (hr : n < 2^r) (i : ℕ) :
    clock (y d n) ^ (2^r-1) * orbit (2^r) (y d n) i =
      orbit (2^r) (y d n) (i+(d+1)) * clock (y d n) ^ (2^r-1) := by
  let _ : CharP (T d n) 2 := Presentation.char (trunc _ n)
    (fun _ h => down X (Nat.succ_pos n) h)
  have hp : 0 < 2^r := by positivity
  have hu := Cycling.killed (y d n) (terminal _ n) hr
  rw [Cycling.turn hp hu]
  change _ = (clock (y d n) ^ (2^r-1) * _ * clock (y d n)) * _
  rw [mul_assoc _ (clock (y d n)), (Cycling.undo hp hu).1,mul_one]

variable (φ : Space M d C n r →ₐ[M] A M V) (ht : d+2 ≤ 12)
    (he : ∀ i, φ (coeR M _ (letters d C n (2^r) i)) ∈ power M V 1)
    (hn : power M V n = ⊥)

theorem initial_alphabet (i : ℕ) :
    φ (coeR M _ (alphabet d C n r i)) =
      (initial φ ht he hn).ev (orbit (2^r) (y d n) i) := by
  let p := drop d C n (2^r)
  have h : p (orbit (2^r) (y d n) i) = alphabet d C n r i :=
    congrFun (Cycling.mapped p.toRingHom (y d n) (H:=2^r)) i
  exact congrArg (fun z => φ (coeR M _ z)) h.symm

include he in
theorem image_weight :
    Weights (fun m => (power M V m).toAddSubgroup)
      ((ev φ).toRingHom ∘ orbit (2^r) (y d n)) := by
  refine ⟨(show (1 : A M V) ∈ (⊤ : Submodule M (A M V)) from Submodule.mem_top),fun _ _ h => power_antitone M V h,
    fun ha hb => mul_mem_add M V ha hb,?_⟩
  intro i
  change ev φ (orbit (2^r) (y d n) i) ∈ power M V 1
  rw [orbit,map_mul,map_mul]
  exact mul_mem_right M V _ _ _ (mul_mem_left M V _ _ _ (he _))

theorem initial_chart (hl : DirectGrowth.labels C (d+1) = true) (hL : 10 ≤ n)
    (hr : n < 2^r) (hf : d+1 = 8 ∨ d+1 = 10) :
    Chart (initial φ ht he hn) (fun m => (power M V m).toAddSubgroup)
      (orbit (2^r) (y d n)) (clock (y d n) ^ (2^r-1)) n (d+1) := by
  have hg := Cycling.orb_weight (y d n) (2^r)
  have hh := image_weight φ he
  refine ⟨hg,hh,hL,hf,clock_unit hg ?_ _,?_,inverse_shift hr,?_⟩
  · rw [clock,add_sub_cancel_left]
    exact letter _ _
  · rw [map_pow]
    apply clock_unit hh
    rw [clock,map_add,map_one,add_sub_cancel_left]
    exact he _
  · intro i hi s
    let p := drop d C n (2^r)
    have hz : p (DirectCode.equation (orbit (2^r) (y d n)) n i s) = 0 :=
      (Cycling.map_eq d p.toRingHom (y d n) s _ _).trans
        ((law _ _ _).mp (Cycling.equations d C n (2^r)) s _ _ (allowed_slot hl hi hL))
    change φ (coeR M _ (p _)) = 0
    rw [hz,map_zero,map_zero]

theorem adjusted_chart (hl : DirectGrowth.labels C (d+1) = true) (hL : 10 ≤ n)
    (hr : n < 2^r) (hf : d+1 = 8 ∨ d+1 = 10) (b : Fin (d+2) → Fin 12 → A M V) :
    Chart (postFox ht b (initial φ ht he hn)) (fun m => (power M V m).toAddSubgroup)
      (orbit (2^r) (y d n)) (clock (y d n) ^ (2^r-1)) n (d+1) :=
  post_chart ht b (initial_chart φ ht he hn hl hL hr hf)

end
end UnitDistance.BinaryTower.Presentation.CoinFox
