module

public import UnitDistance.Octic.Group.Elementary
public import UnitDistance.GroupAugmentationGeneratorHom
public import Mathlib.Data.List.FinRange

@[expose] public section
set_option autoImplicit false

/-!
# Products of commuting involutions

The same normal form is used for elementary local factors and each of
the three translation coordinates of the dyadic factors.
-/

noncomputable section
namespace UnitDistance.Octic.Word

abbrev F := ZMod 2
variable {G : Type} [Group G] {m : ℕ}

def bit (a : G) (x : F) := if x = 0 then 1 else a

theorem casesF : ∀ x : F, x = 0 ∨ x = 1 := by decide +kernel

@[simp] theorem bit_zero (a : G) : bit a 0 = 1 := ite_eq_left rfl
@[simp] theorem bit_one (a : G) : bit a 1 = a := ite_eq_right one_ne_zero

theorem bit_add (a : G) (ha : a^2=1) (x y : F) :
    bit a (x+y) = bit a x * bit a y := by
  rcases casesF x with rfl | rfl <;> rcases casesF y with rfl | rfl <;>
    simp [CharTwo.add_self_eq_zero, ← pow_two, ha]

def prod (a : Fin m → G) (x : Fin m → F) (l : List (Fin m)) : G :=
  (l.map fun i => bit (a i) (x i)).prod

@[simp] theorem nil (a : Fin m → G) (x : Fin m → F) : prod a x [] = 1 := rfl
@[simp] theorem cons (a : Fin m → G) (x : Fin m → F) (i l) :
    prod a x (i::l) = bit (a i) (x i) * prod a x l := rfl

theorem commute_prod (a : Fin m → G) (x : Fin m → F) (l : List (Fin m))
    (b : G) (h : ∀ i, Commute b (a i)) : Commute b (prod a x l) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [cons]
    exact Commute.mul_right (by unfold bit; split; exact Commute.one_right _; exact h i) ih

theorem add (a : Fin m → G) (ha : ∀ i, a i ^ 2 = 1)
    (hc : ∀ i j, Commute (a i) (a j))
    (x y : Fin m → F) (l : List (Fin m)) :
    prod a (x+y) l = prod a x l * prod a y l := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have h : Commute (bit (a i) (y i)) (prod a x l) := by
      unfold bit
      split
      · exact Commute.one_left _
      exact commute_prod _ _ _ _ (hc i)
    rw [cons, cons, cons, Pi.add_apply, bit_add _ (ha i), ih]
    simp only [mul_assoc, h.left_comm]

theorem single (a : Fin m → G) (i : Fin m) (t : F)
    (l : List (Fin m)) (hl : l.Nodup) :
    prod a (Pi.single i t) l = if i ∈ l then bit (a i) t else 1 := by
  induction l with
  | nil => simp
  | cons j l ih =>
    obtain ⟨hn,hu⟩ := List.nodup_cons.mp hl
    by_cases he : i = j
    · subst j
      simp [ih hu, hn]
    · simp [ih hu, he, Ne.symm he]

def vec (a : Fin m → G) (x : Fin m → F) := prod a x (List.finRange m)

@[simp] theorem vec_single (a : Fin m → G) (i : Fin m) (t : F) :
    vec a (Pi.single i t) = bit (a i) t := by
  rw [vec, single _ _ _ _ (List.nodup_finRange _), ite_eq_left (List.mem_finRange _)]

@[simp] theorem vec_zero (a : Fin m → G) : vec a 0 = 1 := by
  simp [vec, prod]

theorem vec_add (a : Fin m → G) (ha : ∀ i, a i ^ 2 = 1)
    (hc : ∀ i j, Commute (a i) (a j)) (x y : Fin m → F) :
    vec a (x+y) = vec a x * vec a y := add _ ha hc x y _

def elementary (a : Fin m → G) (ha : ∀ i, a i ^ 2 = 1)
    (hc : ∀ i j, Commute (a i) (a j)) : Elementary.D m →* G where
  toFun x := vec a x.toAdd
  map_one' := vec_zero a
  map_mul' x y := vec_add a ha hc x.toAdd y.toAdd

@[simp] theorem elementary_gen (a : Fin m → G) (ha : ∀ i, a i ^ 2 = 1)
    (hc : ∀ i j, Commute (a i) (a j)) (i : Fin m) :
    elementary a ha hc (Elementary.gen m i) = a i := by
  change vec a (Pi.single i 1) = _
  simp

end UnitDistance.Octic.Word
