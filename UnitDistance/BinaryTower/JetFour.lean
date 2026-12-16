module

public import UnitDistance.BinaryTower.JetThree

@[expose] public section

/-! Ordered fourth coefficients. Lists use absolute indices in the scale-four
recursion. Each relation may be shifted by any number of clock ticks. -/

namespace UnitDistance.BinaryTower.DirectGrowth.Jet
open GroupAugmentation
set_option autoImplicit false

def square4 : List (List ℕ) :=
  [[4,4],[3,4,3],[4,3,3],[2,3,4,2],[2,4,3,2],[3,3,3,3],[3,4,2,2],[4,3,2,2]]

def cubic4 : List (List ℕ) :=
  [[4,5,6],[4,6,5],[5,6,4],[6,5,4],[3,5,6,3],[3,6,5,3],
   [4,4,4,6],[4,5,5,5],[4,6,4,4],[5,5,5,4],[5,6,3,3],[6,5,3,3]]

def quartic4 : List (List ℕ) :=
  [[4,5,7,8],[4,5,8,7],[4,7,8,5],[4,8,7,5],[5,7,8,4],[5,8,7,4],[7,8,5,4],[8,7,5,4]]

def QuadOK (f a b c d : ℕ) : Prop :=
  ∀ w ∈ square4 ++ cubic4 ++ quartic4, ∀ i ∈ List.range (5-w.length), ∀ s ∈ List.range f,
    (([a%f,b%f,c%f,d%f].drop i).take w.length) ≠ w.map (fun j => (j+s)%f)

instance (f a b c d : ℕ) : Decidable (QuadOK f a b c d) := by
  unfold QuadOK
  infer_instance

def Four {M U : Type} [Field M] [Group U] (x : ℕ → A M U) (f : ℕ) : Prop :=
  ∀ a b c d, QuadOK f a b c d → ∃ l : A M U →ₗ[M] M,
    power M U 5 ≤ LinearMap.ker l ∧
    ∀ i j k t, l (x i * x j * x k * x t) =
      (if a%f = i%f then 1 else 0) * (if b%f = j%f then 1 else 0) *
      (if c%f = k%f then 1 else 0) * (if d%f = t%f then 1 else 0)

end UnitDistance.BinaryTower.DirectGrowth.Jet
