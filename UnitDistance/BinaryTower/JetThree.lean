module

public import UnitDistance.GroupAugmentation

@[expose] public section

/-! Ordered cubic readings away from repetitions and the four translates of the
lowest non-square label. These conditions are decidable on finite data. -/

namespace UnitDistance.BinaryTower.DirectGrowth.Jet
open GroupAugmentation
set_option autoImplicit false

def TripleOK (f a b c : ℕ) : Prop :=
  a%f ≠ b%f ∧ a%f ≠ c%f ∧ b%f ≠ c%f ∧
    ∀ i : Fin f,
      (a%f,b%f,c%f) ≠ (i.val,(i.val+1)%f,(i.val+2)%f) ∧
      (a%f,b%f,c%f) ≠ (i.val,(i.val+2)%f,(i.val+1)%f) ∧
      (a%f,b%f,c%f) ≠ ((i.val+1)%f,(i.val+2)%f,i.val) ∧
      (a%f,b%f,c%f) ≠ ((i.val+2)%f,(i.val+1)%f,i.val)

instance (f a b c : ℕ) : Decidable (TripleOK f a b c) := by
  unfold TripleOK
  infer_instance

def Three {M U : Type} [Field M] [Group U] (x : ℕ → A M U) (f : ℕ) : Prop :=
  ∀ a b c, TripleOK f a b c → ∃ l : A M U →ₗ[M] M,
    power M U 4 ≤ LinearMap.ker l ∧
    ∀ i j k, l (x i * x j * x k) =
      (if a%f = i%f then 1 else 0) * (if b%f = j%f then 1 else 0) *
      (if c%f = k%f then 1 else 0)

end UnitDistance.BinaryTower.DirectGrowth.Jet
