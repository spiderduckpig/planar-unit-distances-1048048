module

public import UnitDistance.Octic.Group.Frame
public import UnitDistance.Octic.Group.Magnus

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! # Local dyadic maps into the test quotient -/

noncomputable section
namespace UnitDistance.Octic.Test
open Sqrt241.Magnus

def ad (p x : M) : M := p * x * p⁻¹ * x⁻¹

@[simp] theorem ad_first (p x : M) : (ad p x).first = 0 := by
  simp [ad]

theorem ad_second (p x : M) : (ad p x).second = quadraticBracket p.first x.first := by
  ext i j
  exact Sqrt241.Magnus.Group.commutator_second p x i j

theorem ad_zero (p x : M) (hx : x.first = 0) :
    ad p x = ⟨0,0,bracket p.first x.second⟩ := by
  have he : x = (⟨0,x.second,x.third⟩ : M) := by ext <;> simp [hx]
  unfold ad
  conv_lhs => rw [he, Sqrt241.Magnus.Group.conjugate_degreeTwo]
  ext <;> simp only [Sqrt241.Magnus.Group.mul_first,Sqrt241.Magnus.Group.mul_second,
    Sqrt241.Magnus.Group.mul_third,Sqrt241.Magnus.Group.inv_first,
    Sqrt241.Magnus.Group.inv_second,Sqrt241.Magnus.Group.inv_third,Pi.zero_apply,
    bracket,neg_zero,add_zero] <;> ring

theorem ad_ad (p q x : M) :
    ad p (ad q x) = ⟨0,0,bracket p.first (quadraticBracket q.first x.first)⟩ := by
  rw [ad_zero _ _ (ad_first _ _),ad_second]

theorem mapped_commute (d : Data) (x y : M) (h : d.q (ad x y) = 1) :
    Commute (d.q x) (d.q y) := by
  unfold ad at h
  rw [map_mul,map_mul,map_mul,map_inv,map_inv,mul_inv_eq_one] at h
  exact mul_inv_eq_iff_eq_mul.mp h

theorem mapped_action (d : Data) (p x : M)
    (h : Commute (d.q x) (d.q (ad p x))) :
    d.q p * d.q x = d.q x * (d.q (ad p x) * d.q p) := by
  rw [← mul_assoc,h.eq]
  simp only [ad,map_mul,map_inv,inv_mul_cancel_right]

structure Seed (d : Data) where
  p : M
  a : Fin 4 → M
  sq : ∀ i, d.q (a i ^ 2) = 1
  comm : ∀ i j, d.q (ad (a i) (a j)) = 1
  cross : ∀ i j, d.C (bracket (a i).first (quadraticBracket p.first (a j).first)) = 0

namespace Seed
variable {d : Data} (s : Seed d)

def b (i : Fin 4) := ad s.p (s.a i)
def c (i : Fin 4) := ad s.p (s.b i)
@[simp] theorem b1 (i : Fin 4) : (s.b i).first = 0 := ad_first _ _
theorem b2 (i : Fin 4) : (s.b i).second = quadraticBracket s.p.first (s.a i).first :=
  ad_second _ _

theorem ce (i : Fin 4) : s.c i =
    ⟨0,0,bracket s.p.first (quadraticBracket s.p.first (s.a i).first)⟩ := ad_ad _ _ _
@[simp] theorem c1 (i : Fin 4) : (s.c i).first = 0 := by rw [ce]
@[simp] theorem c2 (i : Fin 4) : (s.c i).second = 0 := by rw [ce]

theorem ab (i j : Fin 4) : Commute (d.q (s.a i)) (d.q (s.b j)) := by
  apply mapped_commute
  rw [ad_zero _ _ (s.b1 j),s.b2,d.q_eq_one]
  simp [s.cross]

theorem central (i : Fin 4) (x : M) : Commute (d.q x) (d.q (s.c i)) := by
  apply mapped_commute
  rw [ad_zero _ _ (s.c1 i),s.c2,d.q_eq_one]
  have he : bracket x.first 0 = (0 : W) := by ext; simp [bracket]
  simp [he]

theorem square {d : Data} (x : M) (hx : x.first = 0) : d.q x ^ 2 = 1 := by
  have he : x^2 = 1 := by ext <;> simp [pow_two,hx,CharTwo.add_self_eq_zero]
  rw [← map_pow,he,map_one]

def frame : Dyadic.Frame d.Q where
  p := d.q s.p
  a i := d.q (s.a i)
  b i := d.q (s.b i)
  c i := d.q (s.c i)
  p4 := by rw [← map_pow,pow_four,map_one]
  a2 i := by rw [← map_pow,s.sq]
  b2 i := square _ (s.b1 i)
  c2 i := square _ (s.c1 i)
  aa i j := mapped_commute _ _ _ (s.comm i j)
  ab := s.ab
  ac i j := s.central j _
  bb i j := by
    apply mapped_commute
    have h : ad (s.b i) (s.b j) = 1 := by
      rw [ad_zero _ _ (s.b1 j),s.b1]
      ext <;> simp [bracket]
    rw [h,map_one]
  bc i j := s.central j _
  cc i j := s.central j _
  pa i := mapped_action _ _ _ (s.ab i i)
  pb i := mapped_action _ _ _ (s.central i _)
  pc i := s.central i _

end Seed
end UnitDistance.Octic.Test
