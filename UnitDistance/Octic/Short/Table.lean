module

public import UnitDistance.Octic.Group.Assembly
public import UnitDistance.Octic.Short.Family

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

/-!
# Binary data for the short cut

Both Frobenius lifts can have the same first term. This lets us keep the
mixed relation in the proof of infinitude. The 44 quadratic rows do not
involve the choice of Frobenius lift.
-/

noncomputable section
namespace UnitDistance.Octic.Short.Binary
open Test Sqrt241.Magnus

def inputs : Pattern V := { Table.inputs with p := fun _ => bits 1486 }

theorem adjustment : inputs.p 1 = Table.inputs.p 1 + inputs.a 1 0 + inputs.a 1 1 +
    inputs.a 1 2 + inputs.a 1 3 := by
  funext i
  revert i
  decide +kernel

theorem row_eq (i : Fin 44) : initial inputs (Table.label i) = Table.row i := by
  rw [← Table.row_eq]
  generalize Table.label i = l
  rcases l with ⟨i,j,k⟩ | ⟨i,j,k⟩ | i <;> rfl

def cert : Cert where
  inputs := inputs
  label := Table.label
  row := Table.row
  inv := LinearMap.pi Table.inv
  third := 0
  hrow := row_eq
  hinv i := funext (Table.inverse i)
  hl _ _ := rfl
  hr _ _ := rfl
  dy := Table.coverDy
  tame := Table.coverTame
  cyc := Table.coverCyc
  cross _ _ _ := rfl

def aDual (i : Fin 2) (k : Fin 4) : V →ₗ[K] K :=
  Table.dyadic i k.succ + if i = 1 then Table.dyadic i 0 else 0

def bDual (i : Fin 2) (k : Fin 4) : U →ₗ[K] K :=
  Table.second i k.succ + if i = 1 then Table.second i 0 else 0

theorem aa : ∀ i j k, aDual i k (inputs.a i j) = if j=k then 1 else 0 := by decide +kernel
theorem ap : ∀ i j, aDual i j (inputs.p i) = 0 := by decide +kernel
theorem pp : ∀ i, Table.dyadic i 0 (inputs.p i) = 1 := by decide +kernel
theorem bb : ∀ i j k, bDual i k (quadraticBracket (inputs.p i) (inputs.a i j)) =
    if j=k then 1 else 0 := by decide +kernel
theorem br : ∀ i j, bDual i j (squareTensor (inputs.p i)) = 0 := by decide +kernel
theorem rr : ∀ i, Table.second i 0 (squareTensor (inputs.p i)) = 1 := by decide +kernel

def extra (j : Fin 2) : Fin 3 := j.castSucc

def extraDual : Fin 2 → V →ₗ[K] K := ![sum₁ [4],sum₁ [0]]

theorem extra_read : ∀ j k, extraDual k (inputs.c (extra j)) =
    if j=k then 1 else 0 := by decide +kernel

def dependency (r : Fin 44 → U) : U :=
  r 0 + r 3 + r 5 + r 10 + r 13 + r 15 + r 20 + r 21 +
    r 23 + r 24 + r 26 + r 27 + r 29 + r 30 + r 33 + r 36 + r 39

theorem dep_eq : quadraticBracket (inputs.c 0) (inputs.c 1) = dependency Table.row := by
  funext i j
  revert i j
  decide +kernel

abbrev d (X : Pattern M) := cert.data X

theorem dep_mem (X : Pattern M) :
    quadraticBracket (inputs.c 0) (inputs.c 1) ∈ (d X).S := by
  rw [dep_eq]
  have hr (i) : Table.row i ∈ (d X).S :=
    ⟨Pi.single i 1, coordinateCombination_single Table.row i⟩
  unfold dependency
  repeat' first | exact hr _ | apply Submodule.add_mem

end UnitDistance.Octic.Short.Binary
