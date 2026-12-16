module

public import UnitDistance.MixedTower.Groups.Blocks
public import UnitDistance.Octic.Short.Pairing

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 40000
set_option maxHeartbeats 10000000

/-!
# Detecting the leading coefficients of an exact relation

The probes are ordinary characters of the finite quotient. Two pairs
of masks separate the two 5-adic factors from the rest. This recovers
a triangular change of basis on the second 5-adic factor.
-/

noncomputable section
namespace UnitDistance.MixedTower.Groups.Blocks
open GroupAugmentation Octic.Short

variable {P : Type} [Group P]

variable (g : Letters → P) (w : Words)

/-- The local generator coordinates and dual basis of the global generators. -/
structure Labels where
  χ : Letters → P →* Multiplicative K
  gen_val : ∀ i j, (χ i (g j)).toAdd = if i = j then 1 else 0
  word_val : ∀ j k i, (χ i (gen g w j k)).toAdd = bits (label j k) i

namespace Labels
variable {g w} (q : Labels g w)
include q

def probe (i : Letters) := Probe.ofChar (q.χ i)

theorem read (j : Index) (k : Fin (arity j)) (i : Letters) :
    (q.probe i).φ (letter (gen g w j k)) = bits (label j k) i := by
  rw [probe,Probe.ofChar_letter,q.word_val]

end Labels
section
variable {g : Letters → P} {w : Words} [Finite P]
variable (p q : Probe P 1) {z : Rows P}

theorem pair_total (hz : z ∈ source g w 2) (ht : total g w z = 0) :
    ∑ j, p.pair q (gen g w j) (z j) = 0 := by
  have he := congrArg (p.pair q g) ht
  rw [total_eq,map_sum,map_zero] at he
  rw [← he]
  apply Finset.sum_congr rfl
  intro j _
  exact (p.pair_subst q g (w j) (z j) (((mem_succ g w 1 z).mp hz j).1)).symm

theorem pair_local (hz : z ∈ source g w 2) (i : Index) :
    p.pair q (gen g w i) (z i) = q.pair p (gen g w i) (z i) := by
  obtain ⟨hm,h0⟩ := (mem_succ g w 1 z).mp hz i
  exact p.pair_comm q _ _ hm h0

end

abbrev selected := tame 2

def mask (r : ℕ) : V →ₗ[K] K :=
  ((List.finRange 11).filter (fun i => r.testBit i.val)).map
    (fun i => (LinearMap.proj i : V →ₗ[K] K)) |>.sum

def val (r : ℕ) (j : Index) (k : Fin (arity j)) : K :=
  mask r (bits (label j k))

def dual : ∀ j : Index, Fin (arity j) → ℕ
  | .inl i => ![![10,8,43,3],![4,5,34,3],![1,5,65,3],![2,8,128,3]] i
  | .inr (.inl i) => ![![272,16],![513,1],![1024,1]] i
  | .inr (.inr i) => ![![1],![4],![4],![1]] i

theorem dual_reads (j : Index) (k l : Fin (arity j)) :
    val (dual j k) j l = if l=k then 1 else 0 := by
  revert j
  decide +kernel

def separates (r u : ℕ) : Prop :=
  ∀ j : Index, j ≠ omitted → j ≠ selected →
    (∀ k, val r j k = 0) ∨ (∀ k, val u j k = 0)

theorem sep₁ : separates 1585 1153 := by unfold separates; decide +kernel
theorem sep₂ : separates 1585 472 := by unfold separates; decide +kernel

def fourPlace : Fin 4 → Index := ![omitted,omitted,selected,selected]
def fourPos (i : Fin 4) : Fin (arity (fourPlace i)) :=
  ⟨i.val % 2, by
    have he : arity (fourPlace i) = 2 := by fin_cases i <;> rfl
    omega⟩

def fourRead : Fin 4 → ℕ := ![513,16,1040,17]

theorem four_good : ∀ i j, val (fourRead i) (fourPlace j) (fourPos j) =
    if i=j then 1 else 0 := by decide +kernel

variable {g : Letters → P} {w : Words}

namespace Labels
variable (q : Labels g w)

def form (r : ℕ) : Probe P 1 where
  φ := (mask r).comp (LinearMap.pi (fun i => (q.probe i).φ))
  kill := by
    intro x hx
    have he : LinearMap.pi (fun i => (q.probe i).φ) x = 0 :=
      funext fun i => (q.probe i).kill hx
    change mask r (LinearMap.pi (fun i => (q.probe i).φ) x) = 0
    rw [he,map_zero]

theorem read_mask (r : ℕ) (j : Index) (k : Fin (arity j)) :
    (q.form r).φ (letter (gen g w j k)) = val r j k := by
  have h : LinearMap.pi (fun i => (q.probe i).φ) (letter (gen g w j k)) =
      bits (label j k) := funext fun i => q.read j k i
  rw [form,LinearMap.comp_apply,h]
  rfl

def four : Four P where
  x i := gen g w (fourPlace i) (fourPos i)
  p i := q.form (fourRead i)
  read i j := (q.read_mask _ _ _).trans (four_good i j)

end Labels
end UnitDistance.MixedTower.Groups.Blocks
