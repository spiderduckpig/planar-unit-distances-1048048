module

public import UnitDistance.Octic.Short.Three

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! # Low-degree arithmetic for the three local rows -/

noncomputable section
namespace UnitDistance.Octic.Short
open GroupAugmentation

variable {P : Type} [Group P]

def Cong (n : ℕ) (x y : R P) : Prop := x-y ∈ Fil P n

namespace Cong
variable {n m : ℕ} {x y z w : R P}

@[refl] theorem refl (x : R P) : Cong n x x := by simp [Cong]
@[symm] theorem symm (h : Cong n x y) : Cong n y x := by
  rw [Cong, ← neg_sub]
  exact (Fil P n).neg_mem h
theorem trans (h : Cong n x y) (k : Cong n y z) : Cong n x z := by
  rw [Cong,← sub_add_sub_cancel x y z]
  exact (Fil P n).add_mem h k
theorem add (h : Cong n x y) (k : Cong n z w) : Cong n (x+z) (y+w) := by
  rw [Cong,add_sub_add_comm]
  exact (Fil P n).add_mem h k
theorem mr (h : Cong n x y) (hz : z ∈ Fil P m) : Cong (n+m) (x*z) (y*z) := by
  rw [Cong,← sub_mul]
  exact mul_mem_add K P h hz
theorem ml (h : Cong n x y) (hz : z ∈ Fil P m) : Cong (m+n) (z*x) (z*y) := by
  rw [Cong,← mul_sub]
  exact mul_mem_add K P hz h

theorem sq (h : Cong 2 x y) (hx : x ∈ Fil P 1) (hy : y ∈ Fil P 1) :
    Cong 3 (x*x) (y*y) := (h.mr hx).trans (h.ml hy)

theorem right (h : Cong n x y) (z : R P) : Cong n (x*z) (y*z) :=
  h.mr (show z ∈ Fil P 0 from Submodule.mem_top)

theorem mem_of_right (h : Cong (n+1) x y) (hy : y ∈ Fil P n) : x ∈ Fil P n := by
  rw [← sub_add_cancel x y]
  exact Submodule.add_mem _ (power_succ_le _ _ n h) hy

theorem sum_two (h : Cong (n+1) x y) (hy : y ∈ Fil P n) {u v : R P}
    (hu : u+v ∈ Fil P 1) : x*u+y*v ∈ Fil P (n+1) := by
  rw [show x*u+y*v = (x-y)*u + y*(u+v) by noncomm_ring]
  exact Submodule.add_mem _ (mul_mem_right K P _ _ _ h) (mul_mem_add K P hy hu)

theorem sum_three (hx : Cong (n+1) x z) (hy : Cong (n+1) y z) (hz : z ∈ Fil P n)
    {u v w : R P} (hu : u+v+w ∈ Fil P 1) : x*u+y*v+z*w ∈ Fil P (n+1) := by
  rw [show x*u+y*v+z*w = (x-z)*u + (y-z)*v + z*(u+v+w) by noncomm_ring]
  exact Submodule.add_mem _ (Submodule.add_mem _ (mul_mem_right K P _ _ _ hx)
    (mul_mem_right K P _ _ _ hy)) (mul_mem_add K P hz hu)

end Cong

structure Identities (a b c f r : R P) : Prop where
  a1 : a ∈ Fil P 1
  b1 : b ∈ Fil P 1
  c1 : c ∈ Fil P 1
  f1 : f ∈ Fil P 1
  r1 : r ∈ Fil P 1
  aa : a*a = 0
  bb : b*b = 0
  cc : c*c = 0
  ff : f*f*(f*f) = 0
  rr : r*r*(r*r) = 0
  fa : f*f*a = a*(f*f)
  rb : r*r*b = b*(r*r)
  ab : Cong 2 (a+b) c
  fr : Cong 2 f r

namespace Identities
variable {a b c f r : R P} (s : Identities a b c f r)
include s

theorem commute : Cong 3 (a*b) (b*a) := by
  have h := s.ab.sq ((Fil P 1).add_mem s.a1 s.b1) s.c1
  simpa only [Cong,add_mul,mul_add,s.aa,s.bb,s.cc,zero_add,add_zero,sub_zero,
    sub_eq_add_neg,neg_eq,add_comm] using h

theorem ac : Cong 3 (a*b) (a*c) := by
  have h := s.ab.ml s.a1
  simpa only [mul_add,s.aa,zero_add] using h

theorem aca : a*c*a ∈ Fil P 4 := by
  have h := (s.ac.symm.trans s.commute).mr s.a1
  simpa only [Cong,mul_assoc,s.aa,mul_zero,sub_zero] using h

theorem f_cube : Cong 4 (f*f*f) (r*r*r) :=
  ((s.fr.sq s.f1 s.r1).mr s.f1).trans (s.fr.ml (mul_mem_add K P s.r1 s.r1))

theorem w₁ : Cong 4 (f*f*a+b*(f*f)) (f*f*c) := by
  have h₁ := s.fr.sq s.f1 s.r1
  have h₂ : Cong 4 (b*(f*f)) (f*f*b) := by
    have q := h₁.ml s.b1
    rw [← s.rb] at q
    exact q.trans (h₁.symm.mr s.b1)
  have he := s.ab.ml (mul_mem_add K P s.f1 s.f1)
  rw [mul_add] at he
  exact ((Cong.refl _).add h₂).trans he

theorem w₂ : Cong 4 (r*r*b+a*(r*r)) (f*f*c) := by
  have h₁ := (s.fr.sq s.f1 s.r1).symm
  have h := (h₁.mr s.b1).add (h₁.ml s.a1)
  rw [← s.fa,add_comm (f*f*b),← mul_add] at h
  exact h.trans (s.ab.ml (mul_mem_add K P s.f1 s.f1))

theorem w₃ : Cong 4 (b*a*f) (a*b*r) :=
  (s.commute.symm.mr s.f1).trans (s.fr.ml (mul_mem_add K P s.a1 s.b1))

theorem mixed_zero : (f*f*a+b*(f*f))*a + (b*a*f)*f = 0 ∧
    (r*r*b+a*(r*r))*b + (a*b*r)*r = 0 := by
  constructor
  · rw [add_mul,mul_assoc (f*f),s.aa,mul_zero,zero_add,mul_assoc b,s.fa,
      ← mul_assoc b,mul_assoc (b*a),doubled]
  · rw [add_mul,mul_assoc (r*r),s.bb,mul_zero,zero_add,mul_assoc a,s.rb,
      ← mul_assoc a,mul_assoc (a*b),doubled]

end Identities
end UnitDistance.Octic.Short
