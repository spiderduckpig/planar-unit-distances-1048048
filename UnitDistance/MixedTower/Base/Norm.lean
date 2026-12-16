module

public import UnitDistance.MixedTower.Base.Degree
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.NumberTheory.NumberField.Norm

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-!
# Exact octic norm by three quadratic norms
-/

noncomputable section
open NumberField
namespace UnitDistance.MixedTower.Base

section Pair
variable {R T : Type*} [CommRing R] [CommRing T] {a b : R}

def qeval (f : R →+* T) (z : T) (hz : z^2 = f b*z + f a) :
    QuadraticAlgebra R a b →+* T where
  toFun x := f x.re + f x.im * z
  map_zero' := by simp
  map_one' := by simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_add' x y := by simp; ring
  map_mul' x y := by
    simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,map_add,map_mul]
    linear_combination -(f x.im * f y.im) * hz

theorem qeval_apply (f : R →+* T) (z : T) (hz : z^2 = f b*z + f a)
    (x : QuadraticAlgebra R a b) : qeval f z hz x = f x.re + f x.im * z := rfl

variable {B : Type} [Field B] [NumberField B]
theorem norm_pair (f : R →+* 𝓞 B) (z : 𝓞 B) (hz : z^2 = f b*z + f a)
    (x : QuadraticAlgebra R a b) (σ τ : Gal(B/ℚ))
    (h0 : ∀ y : R, τ (f y) = σ (f y))
    (h1 : τ z = σ (f b) - σ z) :
    σ (qeval f z hz x) * τ (qeval f z hz x) = σ (f x.norm) := by
  have h := congrArg σ (congrArg (algebraMap (𝓞 B) B) hz)
  simp only [map_add,map_mul,map_pow] at h
  simp only [qeval_apply,map_add,map_mul,h0,h1,QuadraticAlgebra.norm_def,map_sub]
  linear_combination -(σ (f x.im))^2 * h

end Pair

abbrev Gauss := QuadraticAlgebra ℤ (-1) 0
abbrev Quart := QuadraticAlgebra Gauss (-4) 1

def m : Quart := ⟨⟨0,2⟩,⟨-1,-1⟩⟩
def t : Quart := ⟨⟨1,0⟩,⟨1,1⟩⟩
abbrev Oct := QuadraticAlgebra Quart m t

def coords (a b c d e f g h : ℤ) : Oct :=
  ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨e,f⟩,⟨g,h⟩⟩⟩

def octNorm (x : Oct) : ℤ := x.norm.norm.norm

namespace Data
variable {B : Type} [Field B] [NumberField B] (D : Data B)

def eval2 : Gauss →+* 𝓞 B := qeval (Int.castRingHom (𝓞 B)) D.iO (by simp [D.iO_sq])

def eval4 : Quart →+* 𝓞 B := qeval D.eval2 D.omegaO (by
  simp [map_ofNat,D.omegaO_sq,sub_eq_add_neg])

theorem eval_m : D.eval4 m = 2*D.iO - (1+D.iO)*D.omegaO := by
  simp [eval4,m,qeval_apply,eval2]
  ring

theorem eval_t : D.eval4 t = 1 + (1+D.iO)*D.omegaO := by
  simp [eval4,t,qeval_apply,eval2]

def eval8 : Oct →+* 𝓞 B := qeval D.eval4 D.wO (by rw [D.eval_m,D.eval_t,D.wO_sq])

theorem norm8_step (x : Oct) (a b : Bool) :
    (∏ c : Bool, D.aut (a,b,c) (D.eval8 x)) =
      D.aut (a,b,true) (D.eval4 x.norm) := by
  let σ := D.aut (a,b,true)
  let τ := D.aut (a,b,false)
  have hi : τ D.i = σ D.i := (D.aut_spec _).1.trans (D.aut_spec (a,b,true)).1.symm
  have hr : τ D.r = σ D.r := (D.aut_spec _).2.1.trans (D.aut_spec (a,b,true)).2.1.symm
  have hu : τ D.u = -σ D.u := by
    simp [τ,σ,(D.aut_spec (a,b,true)).2.2,(D.aut_spec (a,b,false)).2.2,sgn]
  have hv : τ D.v = -σ D.v := by
    apply mul_left_cancel₀ (show τ D.u ≠ 0 from (map_ne_zero_iff _ τ.injective).mpr D.u_ne)
    rw [← map_mul,hu,neg_mul_neg,← map_mul,D.uv,map_mul,map_mul,map_mul,map_mul,
      map_ofNat,map_ofNat,hi,hr]
  have ho : τ D.omega = σ D.omega := by
    simp only [omega,D.z_sq,map_div₀,map_sub,map_one,map_mul,map_neg,map_ofNat,hi,hr]
  have hz : τ D.z = -σ D.z := by
    simp only [z,map_div₀,map_sub,map_one,map_add,map_mul,map_ofNat,hi,hu,hv]
    ring
  rw [Fintype.prod_bool]
  apply norm_pair
  · intro y
    change τ (D.eval4 y) = σ (D.eval4 y)
    simp only [eval4,eval2,qeval_apply,Int.coe_castRingHom,map_add,map_mul,map_intCast,
      coe_iO,coe_omegaO,hi,ho]
  · change τ D.w = σ (D.eval4 t) - σ D.w
    simp only [eval_t,w,map_div₀,map_add,map_one,map_mul,map_ofNat,coe_iO,coe_omegaO,hi,ho,hz]
    ring

theorem norm4_step (x : Quart) (a : Bool) :
    (∏ b : Bool, D.aut (a,b,true) (D.eval4 x)) =
      D.aut (a,true,true) (D.eval2 x.norm) := by
  let σ := D.aut (a,true,true)
  let τ := D.aut (a,false,true)
  have hi : τ D.i = σ D.i := (D.aut_spec _).1.trans (D.aut_spec (a,true,true)).1.symm
  have hr : τ D.r = -σ D.r := by
    simp [τ,σ,(D.aut_spec (a,true,true)).2.1,(D.aut_spec (a,false,true)).2.1,sgn]
  rw [Fintype.prod_bool]
  apply norm_pair
  · intro y
    change τ (D.eval2 y) = σ (D.eval2 y)
    simp only [eval2,qeval_apply,Int.coe_castRingHom,map_add,map_mul,map_intCast,coe_iO,hi]
  · change τ D.omega = σ (D.eval2 1) - σ D.omega
    simp only [omega,D.z_sq,map_div₀,map_sub,map_one,map_mul,map_neg,map_ofNat,hi,hr]
    ring

theorem norm2_step (x : Gauss) :
    (∏ a : Bool, D.aut (a,true,true) (D.eval2 x)) = (x.norm : B) := by
  have h : D.aut (true,true,true) ((Int.castRingHom (𝓞 B)) x.norm) = (x.norm : B) := by simp
  rw [Fintype.prod_bool,← h]
  apply norm_pair
  · intro y; simp
  · simp [map_zero,(D.aut_spec (false,true,true)).1,(D.aut_spec (true,true,true)).1,sgn]

theorem norm_eval8 (x : Oct) : Algebra.norm ℤ (D.eval8 x) = octNorm x := by
  have := D.galois
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int]
  apply (algebraMap ℚ B).injective
  rw [Algebra.norm_eq_prod_automorphisms,map_intCast]
  rw [← D.autEquiv.symm.prod_comp (fun σ => σ (D.eval8 x))]
  change (∏ s : Signs, D.aut s (D.eval8 x)) = _
  rw [Fintype.prod_prod_type]
  simp_rw [Fintype.prod_prod_type,D.norm8_step,D.norm4_step,D.norm2_step]
  rfl

end Data
end UnitDistance.MixedTower.Base
