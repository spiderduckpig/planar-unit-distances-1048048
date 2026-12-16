module

public import UnitDistance.BinaryTower.DirectPrice
public import UnitDistance.BinaryTower.DirectFrob

@[expose] public section

/-! Multiplicative square-root signs as binary group characters. -/
namespace UnitDistance.BinaryTower.ProfileDirect
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open NumberField NumberFieldAnalysis
open scoped Classical
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
noncomputable section

open TenGrowth (k)
open SixGrowth (Character)

variable {B K : Type} [Field B] [Field K] [Algebra B K]

def Signs (B : Type) [Field B] [Algebra B K] (x : K) : Prop :=
  ∀ g : Gal(K/B), g x = x ∨ g x = -x

theorem signs_of_square {x : K} {u : B} (h : x^2 = algebraMap B K u) : Signs B x := by
  intro g
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow,h,g.commutes]

theorem signs_i {x : K} (hx : x^2 = -1) : Signs B x :=
  signs_of_square (u:=-1) (by rw [hx,map_neg,map_one])

variable [CharZero K] {x : K}

theorem not_negated (hn : x ≠ 0) : -x ≠ x := by
  intro h
  apply hn
  linear_combination -h/2

def sign (hx : Signs B x) (hn : x ≠ 0) : Gal(K/B) →* Multiplicative k where
  toFun g := Multiplicative.ofAdd (if g x = x then 0 else 1)
  map_one' := by simp
  map_mul' g h := by
    change Multiplicative.ofAdd (if g (h x) = x then (0:k) else 1) =
      Multiplicative.ofAdd ((if g x = x then 0 else 1) + if h x = x then 0 else 1)
    rcases hx h with hh|hh <;> rcases hx g with hg|hg <;>
      simp [hh,hg,not_negated hn,show (1:k)+1=0 by decide +kernel]

theorem sign_neg (hx : Signs B x) (hn : x ≠ 0) {g : Gal(K/B)} (hg : g x = -x) :
    (sign hx hn g).toAdd = 1 := by
  change (if g x = x then (0:k) else 1) = 1
  rw [hg,if_neg (not_negated hn)]

theorem sign_fixed (hx : Signs B x) (hn : x ≠ 0) {g : Gal(K/B)} (hg : g x = x) :
    sign hx hn g = 1 := by
  change Multiplicative.ofAdd (if g x = x then (0:k) else 1) = 1
  rw [if_pos hg]
  rfl

def character {G : Type} [Group G] (f : G →* Multiplicative k) : Character G where
  val g := (f g).toAdd
  add g h := by rw [map_mul]; rfl

end

end UnitDistance.BinaryTower.ProfileDirect
