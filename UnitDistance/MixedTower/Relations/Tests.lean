module

public import UnitDistance.MixedTower.Groups.Family

@[expose] public section
set_option maxHeartbeats 2500000

/-!
# Six binary tests isolating the non-omitted places

At the designated place the left character cuts out the unramified
quadratic extension, and the right character reads one on a specified
inertial letter. At each of the five other places one character
vanishes identically. The matrices below are verified directly from
the eleven global coordinates.
-/

noncomputable section
namespace UnitDistance.MixedTower.Relations
open Groups

abbrev Place := Fin 6
abbrev F := ZMod 2

def place : Place → Index := ![dy 0, dy 1, dy 2, dy 3, tame 0, tame 2]
abbrev Len (j : Place) := Fin (arity (place j))

def last (j : Place) : Len j :=
  ⟨arity (place j)-1, by
    have : ∀ i, 0 < arity (place i) := by decide +kernel
    have := this j
    omega⟩

def mark (j : Place) : Len j :=
  ⟨arity (place j)-2, by
    have : ∀ i, 1 < arity (place i) := by decide +kernel
    have := this j
    omega⟩

def dot (a : ℕ) : V →ₗ[F] F where
  toFun v := ∑ i, bits a i * v i
  map_add' v w := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring

def left (j : Place) := dot (![1800,16,1036,1640,578,6] j)
def right (j : Place) := dot (![522,1585,578,138,289,1800] j)

def readMask (j : Place) (i : Len j) : ℕ :=
  ![![10,8,128,256],![4,8,34,16],![1,8,65,512],![2,8,128,3],
    ![272,16,0,0],![1024,1,0,0]] j ⟨i.val % 4, by omega⟩

def column (j : Place) (i : Len j) : V := bits (label (place j) i)

theorem at_left : ∀ (j : Place) (k : Len j), left j (column j k) =
    if k = last j then 1 else 0 := by decide +kernel

theorem at_right : ∀ j : Place, right j (column j (mark j)) = 1 := by decide +kernel

theorem at_others : ∀ i j : Place, i ≠ j →
    (∀ k : Len j, left i (column j k) = 0) ∨
    (∀ k : Len j, right i (column j k) = 0) := by decide +kernel

theorem masks : ∀ (j : Place) (i k : Len j),
    dot (readMask j i) (column j k) = if i = k then 1 else 0 := by decide +kernel

theorem different : ∀ j, mark j ≠ last j := by decide +kernel

theorem nonomitted : ∀ j, place j ≠ omitted := by decide +kernel

def interpolate (j : Place) (g : Len j → F) : V →ₗ[F] F :=
  ∑ i, g i • dot (readMask j i)

theorem interpolate_apply (j : Place) (g : Len j → F) (k : Len j) :
    interpolate j g (column j k) = g k := by
  simp [interpolate, LinearMap.sum_apply, masks]

end UnitDistance.MixedTower.Relations
