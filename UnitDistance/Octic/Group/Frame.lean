module

public import UnitDistance.Octic.Group.Directions
public import UnitDistance.Octic.Group.Word

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! # A universal property of the dyadic group -/

noncomputable section
namespace UnitDistance.Octic.Dyadic
open Word

structure Frame (G : Type) [Group G] where
  p : G
  a : Fin 4 → G
  b : Fin 4 → G
  c : Fin 4 → G
  p4 : p^4 = 1
  a2 : ∀ i, a i ^ 2 = 1
  b2 : ∀ i, b i ^ 2 = 1
  c2 : ∀ i, c i ^ 2 = 1
  aa : ∀ i j, Commute (a i) (a j)
  ab : ∀ i j, Commute (a i) (b j)
  ac : ∀ i j, Commute (a i) (c j)
  bb : ∀ i j, Commute (b i) (b j)
  bc : ∀ i j, Commute (b i) (c j)
  cc : ∀ i j, Commute (c i) (c j)
  pa : ∀ i, p * a i = a i * (b i * p)
  pb : ∀ i, p * b i = b i * (c i * p)
  pc : ∀ i, Commute p (c i)

namespace Frame
variable {G : Type} [Group G] (s : Frame G)

def frob (u v : F) := bit s.p u * bit (s.p^2) v

theorem frob_step (u v : F) : s.frob (u+1) (v+u) = s.frob u v * s.p := by
  rcases casesF u with rfl | rfl <;> rcases casesF v with rfl | rfl <;>
    simp only [frob,zero_add,add_zero,CharTwo.add_self_eq_zero,bit_zero,bit_one,one_mul,mul_one]
  · rw [pow_two,mul_assoc]
  · exact pow_two s.p
  · rw [← pow_succ',← pow_succ]
    exact s.p4.symm

theorem p2_a (i : Fin 4) : s.p^2 * s.a i = s.a i * (s.c i * s.p^2) := by
  rw [pow_two, mul_assoc, s.pa, ← mul_assoc, s.pa, mul_assoc,
    mul_assoc, ← mul_assoc s.p (s.b i), s.pb, mul_assoc (s.b i),
    ← mul_assoc (s.b i), ← pow_two, s.b2, one_mul, mul_assoc]

theorem frob_a (u v : F) (i : Fin 4) : s.frob u v * s.a i =
    s.a i * (bit (s.b i) u * (bit (s.c i) v * s.frob u v)) := by
  rcases casesF u with rfl | rfl <;> rcases casesF v with rfl | rfl <;>
    simp only [frob,bit_zero,bit_one,one_mul,mul_one]
  · exact s.p2_a i
  · exact s.pa i
  · rw [mul_assoc,s.p2_a, ← mul_assoc, s.pa, mul_assoc, mul_assoc, (s.pc i).left_comm]

def fn (g : Gamma) := vec s.a g.x * (vec s.b g.y * (vec s.c g.z * s.frob g.u g.v))

@[simp] theorem fn_one : s.fn 1 = 1 := by
  change vec s.a 0 * (vec s.b 0 * (vec s.c 0 * s.frob 0 0)) = _
  simp [frob]

@[simp] theorem fn_phi : s.fn Gamma.phi = s.p := by simp [fn,Gamma.phi,frob]

@[simp] theorem fn_X (i : Fin 4) : s.fn (Gamma.X (Gamma.basis i)) = s.a i := by
  simp [fn, Gamma.X, Gamma.basis, frob]

theorem step_phi (g : Gamma) :
    s.fn (g * Gamma.phi) = s.fn g * s.fn Gamma.phi := by
  rw [fn_phi]
  simp only [fn,Gamma.mul_eq,Gamma.mul,Gamma.phi,Pi.zero_apply,mul_zero,add_zero,
    mul_one,frob_step,mul_assoc]

theorem step_X (g : Gamma) (i : Fin 4) :
    s.fn (g * Gamma.X (Gamma.basis i)) = s.fn g * s.fn (Gamma.X (Gamma.basis i)) := by
  have eq : g * Gamma.X (Gamma.basis i) =
      ⟨g.u, g.v, g.x + Gamma.basis i, g.y + Pi.single i g.u, g.z + Pi.single i g.v⟩ := by
    ext <;> simp [Gamma.mul_eq,Gamma.mul,Gamma.X,Gamma.basis,Pi.single_apply]
  have hab : Commute (s.a i) (vec s.b g.y) := commute_prod _ _ _ _ (s.ab i)
  have hac : Commute (s.a i) (vec s.c g.z) := commute_prod _ _ _ _ (s.ac i)
  have hbc : Commute (bit (s.b i) g.u) (vec s.c g.z) := by
    unfold bit
    split
    · exact Commute.one_left _
    exact commute_prod _ _ _ _ (s.bc i)
  rw [fn_X,eq]
  simp only [fn,vec_add s.a s.a2 s.aa,vec_add s.b s.b2 s.bb,vec_add s.c s.c2 s.cc,
    Gamma.basis,vec_single,bit_one,mul_assoc,frob_a,hab.left_comm,hac.left_comm,hbc.left_comm]

def hom : Gamma →* G :=
  GroupAugmentation.homOfRightGenerators s.fn s.fn_one Gamma.gen Gamma.gen_top (by
    intro g i
    fin_cases i <;> first | exact s.step_phi g | exact s.step_X g _)

@[simp] theorem hom_apply (g : Gamma) : s.hom g = s.fn g := rfl

end Frame
end UnitDistance.Octic.Dyadic
