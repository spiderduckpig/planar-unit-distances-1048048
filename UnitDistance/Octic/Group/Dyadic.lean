module

public import UnitDistance.GroupAugmentationLayers
public import Mathlib.GroupTheory.PGroup
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section
set_option autoImplicit false

/-!
# The length-three dyadic group

Write the linear part as 1 + u T + v T², acting on four copies of
F₂[T]/T³. Over F₂ these four linear parts form a cyclic group of order four.
The three vector coordinates below are coefficients of 1, T and T².
-/

namespace UnitDistance.Octic.Dyadic

abbrev F := ZMod 2
abbrev V := Fin 4 → F

@[ext] structure Gamma where
  u : F
  v : F
  x : V
  y : V
  z : V

namespace Gamma

def mul (g h : Gamma) : Gamma :=
  ⟨g.u + h.u, g.v + h.v + g.u*h.u, g.x + h.x,
    fun i => g.y i + h.y i + g.u*h.x i,
    fun i => g.z i + h.z i + g.u*h.y i + g.v*h.x i⟩

def inv (g : Gamma) : Gamma :=
  ⟨-g.u, -g.v + g.u*g.u, -g.x,
    fun i => -g.y i + g.u*g.x i,
    fun i => -g.z i + g.u*g.y i + (g.v - g.u*g.u)*g.x i⟩

instance : Group Gamma where
  one := ⟨0,0,0,0,0⟩
  mul := mul
  inv := inv
  mul_assoc g h k := by
    change mul (mul g h) k = mul g (mul h k)
    ext <;> simp [mul] <;> ring
  one_mul g := by
    change mul ⟨0,0,0,0,0⟩ g = g
    ext <;> simp [mul]
  mul_one g := by
    change mul g ⟨0,0,0,0,0⟩ = g
    ext <;> simp [mul]
  inv_mul_cancel g := by
    change mul (inv g) g = ⟨0,0,0,0,0⟩
    ext <;> simp [mul, inv] <;> ring_nf <;> simp [show (2:F) = 0 by decide]

def coordinates : Gamma ≃ F × F × V × V × V where
  toFun g := (g.u, g.v, g.x, g.y, g.z)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Finite Gamma := Finite.of_equiv _ coordinates.symm

theorem card : Nat.card Gamma = 2^14 := by
  rw [Nat.card_congr coordinates]
  norm_num [Nat.card_prod, V, F, Nat.card_fun, Nat.card_zmod]

theorem isTwo : IsPGroup 2 Gamma := IsPGroup.of_card card

def phi : Gamma := ⟨1,0,0,0,0⟩
def X (x : V) : Gamma := ⟨0,0,x,0,0⟩
def Y (y : V) : Gamma := ⟨0,0,0,y,0⟩
def Z (z : V) : Gamma := ⟨0,0,0,0,z⟩
def basis (i : Fin 4) : V := Pi.single i 1

@[local simp] theorem one_mk : (⟨0,0,0,0,0⟩ : Gamma) = 1 := rfl
@[local simp] theorem mul_eq (g h : Gamma) : g * h = mul g h := rfl
@[local simp] theorem inv_eq (g : Gamma) : g⁻¹ = inv g := rfl

theorem X_add (a b : V) : X (a+b) = X a * X b := by
  ext <;> simp [X, mul]
theorem Y_add (a b : V) : Y (a+b) = Y a * Y b := by
  ext <;> simp [Y, mul]
theorem Z_add (a b : V) : Z (a+b) = Z a * Z b := by
  ext <;> simp [Z, mul]

theorem phi_sq : phi^2 = ⟨0,1,0,0,0⟩ := by
  ext <;> simp [pow_two, phi, mul, CharTwo.add_self_eq_zero]

theorem phi_four : phi^4 = 1 := by
  rw [show (4:ℕ) = 2*2 by rfl, pow_mul, phi_sq, pow_two]
  change mul _ _ = ⟨0,0,0,0,0⟩
  ext <;> simp [mul, CharTwo.add_self_eq_zero]

/-- Taking a commutator with Frobenius multiplies a translation by T. -/
theorem phi_X (x : V) : phi * X x * phi⁻¹ * (X x)⁻¹ = Y x := by
  ext <;> simp [phi, X, Y, mul, inv] <;> ring_nf <;> simp [show (2:F) = 0 by decide]
theorem phi_Y (x : V) : phi * Y x * phi⁻¹ * (Y x)⁻¹ = Z x := by
  ext <;> simp [phi, Y, Z, mul, inv] <;> ring_nf <;> simp [show (2:F) = 0 by decide]
theorem phi_Z (x : V) : phi * Z x * phi⁻¹ * (Z x)⁻¹ = 1 := by
  change mul (mul (mul phi (Z x)) (inv phi)) (inv (Z x)) = ⟨0,0,0,0,0⟩
  ext <;> simp [phi, Z, mul, inv] <;> ring_nf <;> simp [show (2:F) = 0 by decide]

def linear (u v : F) : Gamma := ⟨u,v,0,0,0⟩

theorem decompose (g : Gamma) :
    g = X g.x * Y g.y * Z g.z * linear g.u g.v := by
  ext <;> simp [X, Y, Z, linear, mul]

theorem linear_factor (u v : F) :
    linear u v = (if u = 0 then 1 else phi) * (if v = 0 then 1 else phi^2) := by
  rw [phi_sq]
  have h : ∀ t : F, t = 0 ∨ t = 1 := by decide +kernel
  rcases h u with rfl | rfl <;> rcases h v with rfl | rfl <;>
    simp only [ite_true, one_ne_zero, ite_false, one_mul, mul_one]
  · rfl
  · rfl
  · rfl
  · ext <;> simp [linear, phi, mul]

end Gamma
end UnitDistance.Octic.Dyadic
