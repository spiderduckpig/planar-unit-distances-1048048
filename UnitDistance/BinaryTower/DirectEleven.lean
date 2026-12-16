module

public import UnitDistance.BinaryTower.DirectDyadicPair
public import UnitDistance.BinaryTower.DirectBasisB
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

/-! Choose the two extra radicands as the actual generators of the two
dyadic ideals. In the other nine coordinates keep the unit order of
the tangent tests. -/

noncomputable section
open WithZero NumberField IsDedekindDomain
open scoped NumberField
open UnitDistance.MixedTower.Relations

namespace UnitDistance.BinaryTower.DirectRelations

open Direct (A B unitA unitB up dyad4 dyad5)
open Direct.Square (word_inj wordB reprB kill_sq)
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
open Finset

def frontBits {m n : ℕ} (T : Finset (Fin (m+n))) :=
  univ.filter fun i : Fin m => Fin.castAdd n i ∈ T

def backBits {m n : ℕ} (T : Finset (Fin (m+n))) :=
  univ.filter fun i : Fin n => Fin.natAdd m i ∈ T

theorem split_empty {m n : ℕ} {T : Finset (Fin (m+n))}
    (hf : frontBits T = ∅) (hl : backBits T = ∅) : T = ∅ := by
  apply eq_empty_of_forall_notMem
  refine Fin.addCases ?_ ?_
  · intro i hi
    have h : i ∈ frontBits T := mem_filter.mpr ⟨mem_univ _,hi⟩
    exact notMem_empty i (hf ▸ h)
  · intro i hi
    have h : i ∈ backBits T := mem_filter.mpr ⟨mem_univ _,hi⟩
    exact notMem_empty i (hl ▸ h)

theorem split_prod {m n : ℕ} {R : Type*} [CommMonoid R] (a : Fin m → R)
    (b : Fin n → R) (T : Finset (Fin (m+n))) :
    (∏ i ∈ T, Fin.append a b i) =
      (∏ i ∈ frontBits T, a i) * ∏ i ∈ backBits T, b i := by
  have h : univ.filter (fun i => i ∈ T) = T := by ext; simp
  conv_lhs => rw [← h,prod_filter,Fin.prod_univ_add]
  simp only [frontBits,backBits,prod_filter,Fin.append_left,Fin.append_right]

def units : Fin 9 → (𝓞 B)ˣ := Fin.append (fun i => up (unitA i)) unitB

def uni (i : Fin 9) : 𝓞 B := (units i).val

def param (j : Fin 2) : 𝓞 B :=
  algebraMap (𝓞 A) (𝓞 B) ((![dyad4,dyad5] j).ev Direct.root)

def radical : Fin 11 → 𝓞 B := Fin.append uni param
def d (j : Fin 11) : B := radical j

theorem param_ideal (i : Fin 2) : Ideal.span {param i} = (dyads i).asIdeal := by
  fin_cases i
  · change _ = Direct.D4
    rw [Direct.D4,Direct.primeOf,Ideal.map_span,Set.image_singleton]
    rfl
  · change _ = Direct.D5
    rw [Direct.D5,Direct.primeOf,Ideal.map_span,Set.image_singleton]
    rfl

theorem param_ne (i : Fin 2) : param i ≠ 0 :=
  fun h => (dyads i).ne_bot ((param_ideal i).symm.trans (Submodule.span_singleton_eq_bot.mpr h))

theorem unit_product (T : Finset (Fin 9)) :
    (∏ i ∈ T, units i) = reprB (frontBits (m:=5) (n:=4) T,backBits (m:=5) (n:=4) T) := by
  refine (split_prod (fun i => up (unitA i)) unitB T).trans ?_
  simp only [reprB,map_prod]

theorem independent_units (T : Finset (Fin 9)) (h : IsSquare ((∏ i ∈ T, units i).val : B)) :
    T = ∅ := by
  let u := ∏ i ∈ T, units i
  obtain ⟨a,ha⟩ := h
  have ha' : a^2 = (u.val:B) := (sq a).trans ha.symm
  have hi : IsIntegral ℤ a := IsIntegral.of_pow (n:=2) (by decide)
    (by rw [ha']; exact u.val.property)
  let b : 𝓞 B := ⟨a,hi⟩
  have hb : b*b = u.val := by apply Subtype.ext; exact (sq a).symm.trans ha'
  have hu : IsUnit b := isUnit_of_mul_isUnit_left (y:=b) (hb.symm ▸ u.isUnit)
  have he : IsSquare u := ⟨hu.unit,Units.ext hb.symm⟩
  unfold u at he
  rw [unit_product] at he
  have hw : wordB (frontBits (m:=5) (n:=4) T,backBits (m:=5) (n:=4) T) = wordB (∅,∅) := by
    rw [show wordB (∅,∅) = 1 by simp [wordB,reprB]]
    exact kill_sq he
  exact split_empty (m:=5) (n:=4) (congrArg Prod.fst (word_inj hw))
    (congrArg Prod.snd (word_inj hw))

end UnitDistance.BinaryTower.DirectRelations
