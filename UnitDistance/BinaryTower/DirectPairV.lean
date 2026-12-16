module

public import UnitDistance.BinaryTower.DirectCount
public import UnitDistance.BinaryTower.DirectDyads
public import UnitDistance.BinaryTower.DirectMarks

@[expose] public section

/-! Binary extension coordinates for verified products at the dyadic and marked primes. -/
namespace UnitDistance.BinaryTower.Direct
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open NumberField Polynomial
noncomputable section

structure W where
  re : V
  im : V
  deriving DecidableEq

namespace W
variable {R : Type*} [CommRing R]

def ev (a : W) (x y : R) := a.re.ev x + a.im.ev x*y
def rem (a : W) (p : ℕ) : W := ⟨a.re.rem p,a.im.rem p⟩
def add (a b : W) : W := ⟨a.re.add b.re,a.im.add b.im⟩
def mul (a b : W) : W :=
  let u := a.im.mul b.im
  ⟨(a.re.mul b.re).add ((u.mul m).scale (-1)),
    ((a.re.mul b.im).add (a.im.mul b.re)).add u⟩
def C (a : V) : W := ⟨a,V.C 0⟩
def adj (a : V) : W := ⟨a,V.C 1⟩

theorem ev_C (x y : R) (a : V) : (C a).ev x y = a.ev x := by simp [ev,C,V.ev_C]
theorem ev_adj (x y : R) (a : V) : (adj a).ev x y = y+a.ev x := by
  simp [ev,adj,V.ev_C,add_comm]

theorem ev_rem {p : ℕ} (hp : (p:R) = 0) (x y : R) (a : W) :
    (a.rem p).ev x y = a.ev x y := by simp [ev,rem,V.ev_rem _ hp]

theorem ev_add (x y : R) (a b : W) : (a.add b).ev x y = a.ev x y + b.ev x y := by
  simp only [ev,add,V.ev_add]
  ring

theorem ev_mul {x y : R} (hx : H x = 0) (hy : y^2-y+m.ev x = 0) (a b : W) :
    (a.mul b).ev x y = a.ev x y * b.ev x y := by
  simp only [mul,ev,V.ev_add,V.ev_mul hx,V.ev_scale,Int.cast_neg,Int.cast_one]
  linear_combination -a.im.ev x * b.im.ev x * hy

theorem step {x y z : R} {p : ℕ} (hx : H x = 0) (hy : y^2-y+m.ev x = 0) (hp : (p:R) = 0)
    {d e : ℕ} {a b : W} (ha : z^d = a.ev x y) (hb : z^e = b.ev x y)
    (c : W) (hc : (a.mul b).rem p = c) : z^(d+e) = c.ev x y := by
  rw [pow_add,ha,hb,← hc,ev_rem hp,ev_mul hx hy]

theorem lift {x y : R} (hp : ((4:ℕ):R) = 0) {a b : W}
    (h : a.rem 4 = ((C (V.C 1)).add (b.add b)).rem 4) :
    a.ev x y = 1+2*b.ev x y := by
  rw [← ev_rem hp x y a,h,ev_rem hp,ev_add,ev_add,ev_C,V.ev_C,Int.cast_one,two_mul]

end W

end

end UnitDistance.BinaryTower.Direct
