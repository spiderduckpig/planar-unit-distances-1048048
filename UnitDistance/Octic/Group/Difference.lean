module

public import UnitDistance.GroupAugmentation
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section
set_option autoImplicit false

/-!
# Finite differences on a quotient

A function of degree at most n on a covering group that is constant on
fibres of a surjection is constant on the (n+1)st dimension subgroup
of the quotient. No Jennings equality for the quotient is needed.
-/

noncomputable section
namespace UnitDistance.Octic.Difference
open GroupAugmentation

variable {G H W : Type*} [Group G] [Group H] [AddCommGroup W]

def Deg : ℕ → (G → W) → Prop
  | 0, f => ∀ x, f x = f 1
  | n+1, f => ∀ y, Deg n (fun x => f (x*y) - f x)

variable (R : Type*) [CommRing R] [Module R W]

def eval (f : H → W) : A R H →ₗ[R] W :=
  (Finsupp.linearCombination R f).comp (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

@[simp] theorem eval_delta (f : H → W) (g : H) : eval R f (delta R g) = f g := by
  simp [eval, delta]

theorem eval_translate (f : H → W) (a : A R H) (h : H) :
    eval R f (a * delta R h) - eval R f a =
      eval R (fun x => f (x*h) - f x) a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [add_mul, map_add, map_add, add_sub_add_comm, ha, hb, map_add]
  | single g c =>
    have he : MonoidAlgebra.single g c = c • delta R g := by simp [delta]
    rw [he, smul_mul_assoc, delta_mul, map_smul, map_smul, map_smul, ← smul_sub]
    simp

variable (q : G →* H) (hq : Function.Surjective q)
include hq

theorem eval_zero (n : ℕ) (f : H → W) (hf : Deg n (fun g => f (q g)))
    (a : A R H) (ha : a ∈ power R H (n+1)) : eval R f a = 0 := by
  induction n generalizing f a with
  | zero =>
    have hc : eval R f a = augmentation R H a • f (q 1) := by
      clear ha
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => rw [map_add, map_add, add_smul, ha,hb]
      | single g c =>
        obtain ⟨x, rfl⟩ := hq g
        have he : MonoidAlgebra.single (q x) c = c • delta R (q x) := by simp [delta]
        rw [augmentation_single, he, map_smul, eval_delta, show f (q x) = f (q 1) from hf x]
    rw [power_one] at ha
    change augmentation R H a = 0 at ha
    rw [hc, ha, zero_smul]
  | succ n ih =>
    induction ha using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => simp [ha,hb]
    | smul r a _ ha => simp [ha]
    | mem z hz =>
      obtain ⟨u,hu,v,hv,rfl⟩ := hz
      have he : eval R f (u*v) = augmentation R H v • eval R f u := by
        clear hv
        induction v using MonoidAlgebra.induction_linear with
        | zero => simp
        | add a b ha hb => rw [mul_add, map_add, map_add, add_smul, ha, hb]
        | single g c =>
          obtain ⟨x, rfl⟩ := hq g
          have he : MonoidAlgebra.single (q x) c = c • delta R (q x) := by simp [delta]
          rw [augmentation_single, he, mul_smul_comm, map_smul]
          congr 1
          apply sub_eq_zero.mp
          rw [eval_translate]
          apply ih _ _ u hu
          simpa only [map_mul] using hf x
      rw [he, hv, zero_smul]

theorem eq_on_dimension (n : ℕ) (f : G → W) (hf : Deg n f)
    (h : ∀ x y, q x = q y → f x = f y)
    (g : G) (hg : q g ∈ dimensionSubgroup R H (n+1)) : f g = f 1 := by
  let u (y : H) := f (hq y).choose
  have hu : ∀ x, u (q x) = f x := fun x => h _ x (hq (q x)).choose_spec
  have hd : Deg n (fun x => u (q x)) := by simpa only [hu]
  have ht := eval_zero R q hq n u hd (delta R (q g) - 1) hg
  rw [map_sub,eval_delta,← delta_one R,eval_delta,← map_one q,hu,hu] at ht
  exact sub_eq_zero.mp ht

end UnitDistance.Octic.Difference
