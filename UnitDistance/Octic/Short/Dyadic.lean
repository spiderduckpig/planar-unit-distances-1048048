module

public import UnitDistance.Octic.Group.Directions

@[expose] public section
set_option autoImplicit false

/-!
# The shorter dyadic group

The linear parameters record the two bits of a power of Frobenius.
It acts on four copies of F₂[T]/T² as multiplication by 1 + T.
-/

namespace UnitDistance.Octic.Short

open _root_.UnitDistance.Octic.Dyadic

@[ext] structure Gamma where
  u : F
  v : F
  x : V
  y : V

namespace Gamma

def mul (g h : Gamma) : Gamma :=
  ⟨g.u + h.u, g.v + h.v + g.u*h.u, g.x + h.x,
    fun i => g.y i + h.y i + g.u*h.x i⟩

def inv (g : Gamma) : Gamma :=
  ⟨-g.u, -g.v + g.u*g.u, -g.x,
    fun i => -g.y i + g.u*g.x i⟩

instance : Group Gamma where
  one := ⟨0,0,0,0⟩
  mul := mul
  inv := inv
  mul_assoc g h k := by
    change mul (mul g h) k = mul g (mul h k)
    ext <;> simp [mul] <;> ring
  one_mul g := by
    change mul ⟨0,0,0,0⟩ g = g
    ext <;> simp [mul]
  mul_one g := by
    change mul g ⟨0,0,0,0⟩ = g
    ext <;> simp [mul]
  inv_mul_cancel g := by
    change mul (inv g) g = ⟨0,0,0,0⟩
    ext <;> simp [mul, inv] <;> ring_nf <;> simp [show (2:F) = 0 by decide]

def coordinates : Gamma ≃ F × F × V × V where
  toFun g := (g.u, g.v, g.x, g.y)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Finite Gamma := Finite.of_equiv _ coordinates.symm

theorem card : Nat.card Gamma = 2^10 := by
  rw [Nat.card_congr coordinates]
  norm_num [Nat.card_prod, V, F, Nat.card_fun, Nat.card_zmod]

theorem isTwo : IsPGroup 2 Gamma := IsPGroup.of_card card

def phi : Gamma := ⟨1,0,0,0⟩
def X (x : V) : Gamma := ⟨0,0,x,0⟩
def Y (y : V) : Gamma := ⟨0,0,0,y⟩
def basis (i : Fin 4) : V := Pi.single i 1

@[local simp] theorem one_mk : (⟨0,0,0,0⟩ : Gamma) = 1 := rfl
@[local simp] theorem mul_eq (g h : Gamma) : g * h = mul g h := rfl
@[local simp] theorem inv_eq (g : Gamma) : g⁻¹ = inv g := rfl

theorem X_add (a b : V) : X (a+b) = X a * X b := by
  ext <;> simp [X, mul]
theorem Y_add (a b : V) : Y (a+b) = Y a * Y b := by
  ext <;> simp [Y, mul]

theorem phi_sq : phi^2 = ⟨0,1,0,0⟩ := by
  ext <;> simp [pow_two, phi, mul, CharTwo.add_self_eq_zero]

theorem phi_four : phi^4 = 1 := by
  rw [show (4:ℕ) = 2*2 by rfl, pow_mul, phi_sq, pow_two]
  change mul _ _ = ⟨0,0,0,0⟩
  ext <;> simp [mul, CharTwo.add_self_eq_zero]

/-- Taking a commutator with Frobenius multiplies a translation by T. -/
theorem phi_X (x : V) : phi * X x * phi⁻¹ * (X x)⁻¹ = Y x := by
  ext <;> simp [phi, X, Y, mul, inv] <;> ring_nf <;> simp [show (2:F) = 0 by decide]
theorem X_sq (x : V) : X x ^ 2 = 1 := by
  rw [pow_two]
  change mul (X x) (X x) = ⟨0,0,0,0⟩
  ext <;> simp [X, mul, CharTwo.add_self_eq_zero]

theorem central (g : Gamma) : phi^2 * g = g * phi^2 := by
  rw [phi_sq]
  ext <;> simp [mul, add_comm]

def linear (u v : F) : Gamma := ⟨u,v,0,0⟩

theorem decompose (g : Gamma) :
    g = X g.x * Y g.y * linear g.u g.v := by
  ext <;> simp [X, Y, linear, mul]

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

/-- Discard the T² coordinates of the longer group. -/
def drop : Dyadic.Gamma →* Gamma where
  toFun g := ⟨g.u,g.v,g.x,g.y⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def rep (g : Gamma) : Dyadic.Gamma := ⟨g.u, g.v, g.x, g.y, 0⟩

theorem drop_rep (g : Gamma) : drop (rep g) = g := rfl

theorem rep_drop (g : Dyadic.Gamma) : rep (drop g) * Dyadic.Gamma.Z g.z = g := by
  change Dyadic.Gamma.mul ⟨g.u,g.v,g.x,g.y,0⟩ (Dyadic.Gamma.Z g.z) = g
  ext <;> simp [Dyadic.Gamma.mul, Dyadic.Gamma.Z]

variable {P : Type} [Group P] (f : Dyadic.Gamma →* P)
    (hf : ∀ z, f (Dyadic.Gamma.Z z) = 1)

include hf in
theorem factor_eq (g : Dyadic.Gamma) : f (rep (drop g)) = f g := by
  have h := congrArg f (rep_drop g)
  simpa only [map_mul,hf,mul_one] using h

def factor (hZ : ∀ z, f (Dyadic.Gamma.Z z) = 1) : Gamma →* P where
  toFun g := f (rep g)
  map_one' := f.map_one
  map_mul' g h := by
    rw [← map_mul]
    exact factor_eq f hZ (rep g * rep h)

end Gamma
end UnitDistance.Octic.Short
