module

public import UnitDistance.Octic.Group.Pattern
public import UnitDistance.Octic.Group.Seed

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Extending arbitrary tails on 44 independent initial forms

Both left and right products by row vectors are killed. The correction
map is obtained from a linear left inverse of the row matrix.
-/

noncomputable section
namespace UnitDistance.Octic.Test
open Sqrt241.Magnus

abbrev TwoTensor := V →ₗ[K] U →ₗ[K] W

def lTensor : TwoTensor where
  toFun x := {
    toFun := left x
    map_add' y z := by ext; simp [left,mul_add]
    map_smul' r y := by ext; simp [left,smul_eq_mul]; ring }
  map_add' x y := by ext; simp [left,add_mul]
  map_smul' r x := by ext; simp [left,smul_eq_mul,mul_assoc]

def rTensor : TwoTensor where
  toFun x := {
    toFun b := right b x
    map_add' y z := by ext; simp [right,add_mul]
    map_smul' r y := by ext; simp [right,smul_eq_mul,mul_assoc] }
  map_add' x y := by ext; simp [right,mul_add]
  map_smul' r x := by ext; simp [right,smul_eq_mul]; ring

theorem vanish {A B : Type} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    {n : ℕ} (f : A →ₗ[K] B) (row : Fin n → A) (h : ∀ i, f (row i) = 0)
    (x : A) (hx : x ∈ LinearMap.range (coordinateCombination row)) : f x = 0 := by
  obtain ⟨v,rfl⟩ := hx
  have he : f.comp (coordinateCombination row) = 0 := by
    apply linearMap_ext_single
    intro i
    simp [h]
  exact DFunLike.congr_fun he v

theorem product_vanish (C : W →ₗ[K] D) (m : TwoTensor) (row : Fin 44 → U)
    (h : ∀ i j, C (m (e i) (row j)) = 0)
    (x : V) (b : U) (hb : b ∈ LinearMap.range (coordinateCombination row)) :
    C (m x b) = 0 := by
  have he : C.comp (m.flip b) = 0 := by
    apply linearMap_ext_single
    intro i
    exact vanish (C.comp (m (e i))) row (h i) b hb
  exact DFunLike.congr_fun he x

def relator (X : Pattern M) := form (fun x => x^2) ad X

theorem relator_first (X : Pattern M) (l : Label) : (relator X l).first = 0 := by
  rcases l with ⟨i,j,k⟩ | ⟨i,j,k⟩ | i
  · simp only [relator,form]; split <;> simp
  · simp only [relator,form]; split <;> simp
  · simp [relator,form]

theorem relator_second (X : Pattern M) (l : Label) :
    (relator X l).second = initial (X.map (fun x => x.first)) l := by
  rcases l with ⟨i,j,k⟩ | ⟨i,j,k⟩ | i
  · simp only [relator,initial,form,Pattern.map]; split <;> simp [square_second,ad_second]
  · simp only [relator,initial,form,Pattern.map]; split <;> simp [square_second,ad_second]
  · simp [relator,initial,form,Pattern.map,square_second]

structure Cert where
  inputs : Pattern V
  label : Fin 44 → Label
  row : Fin 44 → U
  inv : U →ₗ[K] (Fin 44 → K)
  third : W →ₗ[K] D
  hrow : ∀ i, initial inputs (label i) = row i
  hinv : ∀ i, inv (row i) = Pi.single i 1
  hl : ∀ i j, third (left (e i) (row j)) = 0
  hr : ∀ i j, third (right (row j) (e i)) = 0
  dy : ∀ i j k, j ≤ k → ∃ r, label r = .inl (i,j,k)
  tame : ∀ i j k, j ≤ k → ∃ r, label r = .inr (.inl (i,j,k))
  cyc : ∀ i, ∃ r, label r = .inr (.inr i)
  cross : ∀ i j k, third (bracket (inputs.a i j)
    (quadraticBracket (inputs.p i) (inputs.a i k))) = 0

namespace Cert
variable (s : Cert) (X : Pattern M)

def data : Data where
  S := LinearMap.range (coordinateCombination s.row)
  C := s.third
  T := s.third.comp ((coordinateCombination (fun i => (relator X (s.label i)).third)).comp s.inv)
  cl := product_vanish s.third lTensor s.row s.hl
  cr := product_vanish s.third rTensor s.row s.hr

variable (hX : X.map (fun x => x.first) = s.inputs)
include hX

theorem killed (l : Label) (hl : ∃ r, s.label r = l) :
    (s.data X).q (relator X l) = 1 := by
  obtain ⟨i,rfl⟩ := hl
  rw [Data.q_eq_one,relator_first,relator_second,hX,s.hrow]
  refine ⟨rfl,⟨Pi.single i 1, coordinateCombination_single _ _⟩,?_⟩
  simp only [data,LinearMap.comp_apply,s.hinv,coordinateCombination_single]

theorem tame_sq (i : Fin 7) (j : Fin 2) : (s.data X).q (X.t i j)^2 = 1 := by
  simpa only [relator,form,ite_true,map_pow] using s.killed X hX _ (s.tame i j j le_rfl)

theorem cyclic_sq (i : Fin 3) : (s.data X).q (X.c i)^2 = 1 := by
  simpa only [relator,form,map_pow] using s.killed X hX _ (s.cyc i)

theorem tame_comm (i : Fin 7) (j k : Fin 2) :
    Commute ((s.data X).q (X.t i j)) ((s.data X).q (X.t i k)) := by
  have h (j k : Fin 2) (hjk : j < k) :
      Commute ((s.data X).q (X.t i j)) ((s.data X).q (X.t i k)) := by
    apply mapped_commute
    simpa only [relator,form,ite_eq_right hjk.ne] using s.killed X hX _ (s.tame i j k hjk.le)
  rcases lt_trichotomy j k with h'|rfl|h'
  · exact h _ _ h'
  · exact Commute.refl _
  · exact (h _ _ h').symm

theorem dy_comm (i : Fin 2) (j k : Fin 4) : (s.data X).q (ad (X.a i j) (X.a i k)) = 1 := by
  have h (j k : Fin 4) (hjk : j < k) :
      (s.data X).q (ad (X.a i j) (X.a i k)) = 1 := by
    simpa only [relator,form,ite_eq_right hjk.ne] using s.killed X hX _ (s.dy i j k hjk.le)
  rcases lt_trichotomy j k with h'|rfl|h'
  · exact h _ _ h'
  · simp [ad]
  · rw [show ad (X.a i j) (X.a i k) = (ad (X.a i k) (X.a i j))⁻¹ by simp [ad,mul_assoc],
      map_inv,h _ _ h',inv_one]

def seed (i : Fin 2) : Seed (s.data X) where
  p := X.p i
  a := X.a i
  sq j := by simpa only [relator,form,ite_true] using s.killed X hX _ (s.dy i j j le_rfl)
  comm := s.dy_comm X hX i
  cross j k := by
    have h := s.cross i j k
    rw [← hX] at h
    exact h

end Cert
end UnitDistance.Octic.Test
