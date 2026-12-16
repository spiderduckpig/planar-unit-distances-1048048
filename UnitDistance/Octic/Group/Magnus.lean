module

public import Mathlib.Algebra.Module.Pi
public import UnitDistance.Octic.Group.Difference
public import UnitDistance.Sqrt241.GroupData.MagnusFree

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# The degree-three test quotient

The third coordinate has a linear correction depending on the actual
cubic tails of the quadratic relators. A two-sided tensor annihilator
guarantees that the corrected quantity descends to the quotient.
-/

noncomputable section
namespace UnitDistance.Octic.Test
open GroupAugmentation Sqrt241.Magnus

abbrev K := ZMod 2
abbrev V := V₁ 12 K
abbrev U := V₂ 12 K
abbrev W := V₃ 12 K
abbrev M := Sqrt241.Magnus.Group 12 K
abbrev D := Fin 8 → K

def left (x : V) (b : U) : W := fun i j k => x i * b j k
def right (b : U) (x : V) : W := fun i j k => b i j * x k

structure Data where
  S : Submodule K U
  C : W →ₗ[K] D
  T : U →ₗ[K] D
  cl : ∀ (x : V) (b : U), b ∈ S → C (left x b) = 0
  cr : ∀ (x : V) (b : U), b ∈ S → C (right b x) = 0

namespace Data
variable (d : Data)

abbrev N := relationSubgroup d.S d.C d.T

instance normal : (N d).Normal := by
  apply relationSubgroup_normal
  intro x b hb
  change d.C (left x b - right b x) = 0
  rw [map_sub,d.cl _ _ hb,d.cr _ _ hb,sub_zero]

abbrev Q := M ⧸ d.N
abbrev q : M →* d.Q := QuotientGroup.mk' d.N

theorem surj : Function.Surjective d.q := QuotientGroup.mk'_surjective _

@[simp] theorem q_eq_one (x : M) :
    d.q x = 1 ↔ x.first = 0 ∧ x.second ∈ d.S ∧ d.C x.third = d.T x.second :=
  QuotientGroup.eq_one_iff x

theorem descend {A : Type} (f : M → A)
    (h : ∀ x y : M, y.first = 0 → y.second ∈ d.S → d.C y.third = d.T y.second →
      f (x*y) = f x) (x y : M) (he : d.q x = d.q y) : f x = f y := by
  obtain ⟨h1,h2,h3⟩ := (d.q_eq_one (x⁻¹*y)).mp (by rw [map_mul, map_inv, he, inv_mul_cancel])
  simpa using (h x (x⁻¹*y) h1 h2 h3).symm

theorem first (g : M) (hg : d.q g ∈ dimensionSubgroup K d.Q 2) : g.first = 0 := by
  apply Difference.eq_on_dimension K d.q d.surj 1 (fun z => z.first) _ _ g hg
  · intro y x
    simp
  · apply d.descend
    intro x y hy _ _
    simp [hy]

theorem mul_second_zero (x y : M) (h : y.first = 0) :
    (x*y).second = x.second + y.second := by ext i j; simp [h]

theorem mul_third_zero (x y : M) (h : y.first = 0) :
    (x*y).third = x.third + y.third + left x.first y.second := by
  ext i j k
  simp [left, h]

theorem second (g : M) (hg : d.q g ∈ dimensionSubgroup K d.Q 3) : g.second ∈ d.S := by
  apply Submodule.Quotient.mk_eq_zero d.S |>.mp
  change d.S.mkQ g.second = 0
  rw [← map_zero d.S.mkQ]
  apply Difference.eq_on_dimension K d.q d.surj 2 (fun z => d.S.mkQ z.second) _ _ g hg
  · intro a b x
    simp only [← map_sub]
    congr 1
    ext i j
    simp
    ring
  · apply d.descend
    intro x y hy hs _
    rw [mul_second_zero _ _ hy,map_add]
    have h0 : d.S.mkQ y.second = 0 := (Submodule.Quotient.mk_eq_zero d.S).mpr hs
    rw [h0, add_zero]

def corrected (x : M) := d.C x.third - d.T x.second

theorem mapDeg {A : Type} [AddCommGroup A] [Module K A] (p : A →ₗ[K] D)
    (n : ℕ) (f : M → A) (h : Difference.Deg n f) :
    Difference.Deg n (fun x => p (f x)) := by
  induction n generalizing f with
  | zero => intro x; dsimp only; rw [show f x = f 1 from h x]
  | succ n ih =>
    intro y
    simp only [← map_sub]
    exact ih _ (h y)

theorem subDeg (n : ℕ) (f g : M → D)
    (hf : Difference.Deg n f) (hg : Difference.Deg n g) :
    Difference.Deg n (fun x => f x - g x) := by
  induction n generalizing f g with
  | zero => intro x; dsimp only; rw [show f x = f 1 from hf x,show g x = g 1 from hg x]
  | succ n ih =>
    intro y
    simp only [sub_sub_sub_comm (f _) (g _) (f _) (g _)]
    exact ih _ _ (hf y) (hg y)

theorem corrected_deg : Difference.Deg 3 d.corrected := by
  apply subDeg 3 (fun x => d.C x.third) (fun x => d.T x.second)
  · apply mapDeg d.C _ (fun x => x.third)
    intro a b c x
    ext i j k
    simp
    ring
  · apply mapDeg d.T _ (fun x => x.second)
    intro a b c x
    ext i j
    simp
    ring

theorem third (g : M) (hg : d.q g ∈ dimensionSubgroup K d.Q 4) :
    d.C g.third = d.T g.second := by
  have he : d.corrected g = d.corrected 1 := by
    apply Difference.eq_on_dimension K d.q d.surj 3 d.corrected d.corrected_deg _ g hg
    apply d.descend
    intro x y hy hs ht
    simp only [corrected, mul_second_zero _ _ hy, mul_third_zero _ _ hy, map_add,
      d.cl _ _ hs, ht]
    abel
  simpa [corrected, sub_eq_zero] using he

theorem fourth : dimensionSubgroup K d.Q 4 = ⊥ := by
  apply le_bot_iff.mp
  intro x hx
  obtain ⟨g,rfl⟩ := d.surj x
  apply (d.q_eq_one g).mpr
  exact ⟨d.first g (dimensionSubgroup_antitone K d.Q (by decide : 2 ≤ 4) hx),
    d.second g (dimensionSubgroup_antitone K d.Q (by decide : 3 ≤ 4) hx),d.third g hx⟩

end Data
end UnitDistance.Octic.Test
