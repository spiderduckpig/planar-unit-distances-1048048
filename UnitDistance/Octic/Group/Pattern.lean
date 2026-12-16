module

public import UnitDistance.Octic.Group.Magnus
public import UnitDistance.Octic.Group.Family

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! # Labelling the local columns and the 44 leading quadratic relations -/

noncomputable section
namespace UnitDistance.Octic.Test
open Sqrt241.Magnus

structure Pattern (A : Type) where
  p : Fin 2 → A
  a : Fin 2 → Fin 4 → A
  t : Fin 7 → Fin 2 → A
  c : Fin 3 → A

namespace Pattern
variable {A B : Type} (X : Pattern A)

def map (f : A → B) : Pattern B :=
  ⟨fun i => f (X.p i),fun i j => f (X.a i j),fun i j => f (X.t i j),fun i => f (X.c i)⟩

def val : ∀ j : Fox.Index, Fin (Fox.arity j) → A
  | .inl i => ![X.p i,X.a i 0,X.a i 1,X.a i 2,X.a i 3]
  | .inr (.inl i) => X.t i
  | .inr (.inr i) => fun _ => X.c i

def ofFamily (f : ∀ j : Fox.Index, Fin (Fox.arity j) → A) : Pattern A :=
  ⟨fun i => f (.inl i) (0 : Fin 5), fun i j => f (.inl i) j.succ,
    fun i => f (.inr (.inl i)), fun i => f (.inr (.inr i)) (0 : Fin 1)⟩

theorem ofFamily_val (f : ∀ j : Fox.Index, Fin (Fox.arity j) → A) (j : Fox.Index)
    (k : Fin (Fox.arity j)) : (ofFamily f).val j k = f j k := by
  rcases j with i | i | i
  · change Fin 5 at k
    fin_cases k <;> rfl
  · rfl
  · change Fin 1 at k
    fin_cases k; rfl

theorem val_map (f : A → B) (j : Fox.Index) (k : Fin (Fox.arity j)) :
    (X.map f).val j k = f (X.val j k) := by
  rcases j with i | i | i
  · change Fin 5 at k
    fin_cases k <;> rfl
  · rfl
  · rfl

theorem ext_val {Y : Pattern A} (h : ∀ j k, X.val j k = Y.val j k) : X = Y := by
  have hp : X.p = Y.p := funext fun i => h (.inl i) (0 : Fin 5)
  have ha : X.a = Y.a := by
    ext i k
    fin_cases k <;> first
      | exact h (.inl i) (1 : Fin 5)
      | exact h (.inl i) (2 : Fin 5)
      | exact h (.inl i) (3 : Fin 5)
      | exact h (.inl i) (4 : Fin 5)
  have ht : X.t = Y.t := funext fun i => funext fun j => h (.inr (.inl i)) j
  have hc : X.c = Y.c := funext fun i => h (.inr (.inr i)) (0 : Fin 1)
  cases X; cases Y; congr

end Pattern

abbrev Label := (Fin 2 × Fin 4 × Fin 4) ⊕ (Fin 7 × Fin 2 × Fin 2) ⊕ Fin 3

def form {A B : Type} (sq : A → B) (comm : A → A → B) (X : Pattern A) : Label → B
  | .inl (i,j,k) => if j=k then sq (X.a i j) else comm (X.a i j) (X.a i k)
  | .inr (.inl (i,j,k)) => if j=k then sq (X.t i j) else comm (X.t i j) (X.t i k)
  | .inr (.inr i) => sq (X.c i)

def initial (X : Pattern V) := form squareTensor quadraticBracket X

def bits (mask : ℕ) : V := fun i => if mask.testBit i.val then 1 else 0
def bits₂ (mask : ℕ) : U :=
  fun i j => if mask.testBit (12*i.val+j.val) then 1 else 0

def sum₁ (l : List (Fin 12)) : V →ₗ[K] K where
  toFun x := (l.map fun i => x i).sum
  map_add' x y := by
    simp only [Pi.add_apply]
    induction l with
    | nil => simp
    | cons i l ih => simp only [List.map_cons,List.sum_cons,ih]; abel
  map_smul' r x := by
    simp only [Pi.smul_apply,RingHom.id_apply]
    induction l with
    | nil => simp
    | cons i l ih => simp only [List.map_cons,List.sum_cons,ih,smul_add]

def sum₂ (l : List (Fin 12 × Fin 12)) : U →ₗ[K] K where
  toFun x := (l.map fun i => x i.1 i.2).sum
  map_add' x y := by
    simp only [Pi.add_apply]
    induction l with
    | nil => simp
    | cons i l ih => simp only [List.map_cons,List.sum_cons,ih]; abel
  map_smul' r x := by
    simp only [Pi.smul_apply,RingHom.id_apply]
    induction l with
    | nil => simp
    | cons i l ih => simp only [List.map_cons,List.sum_cons,ih,smul_add]

def sum₃ (l : List (Fin 12 × Fin 12 × Fin 12)) : W →ₗ[K] K where
  toFun x := (l.map fun i => x i.1 i.2.1 i.2.2).sum
  map_add' x y := by
    simp only [Pi.add_apply]
    induction l with
    | nil => simp
    | cons i l ih => simp only [List.map_cons,List.sum_cons,ih]; abel
  map_smul' r x := by
    simp only [Pi.smul_apply,RingHom.id_apply]
    induction l with
    | nil => simp
    | cons i l ih => simp only [List.map_cons,List.sum_cons,ih,smul_add]

end UnitDistance.Octic.Test
