module

public import UnitDistance.BinaryTower.DirectUnitEval
public import UnitDistance.BinaryTower.DirectMinus

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

/-! The sixth sign is obstructed at both dyads. This uses the completed
local fields with their actual valuations. -/

noncomputable section
open WithZero NumberField IsDedekindDomain
open scoped NumberField
open UnitDistance.MixedTower.Relations

namespace UnitDistance.BinaryTower.DirectRelations

open Direct (B)
open UnitDistance.Local.AdicResidue
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

abbrev Adic (j : Fin 2) := (dyads j).adicCompletion B
abbrev LocalRes (j : Fin 2) := Valued.ResidueField (Adic j)

def reduce (j : Fin 2) : 𝓞 B →+* LocalRes j :=
  (completionResidueEquiv (𝓞 B) B (dyads j)).toRingHom.comp
    (residueMap (𝓞 B) B (dyads j))

theorem reduce_ker (j : Fin 2) : RingHom.ker (reduce j) = (dyads j).asIdeal := by
  exact (RingHom.ker_comp_of_injective (residueMap (𝓞 B) B (dyads j))
    (f:=(completionResidueEquiv (𝓞 B) B (dyads j)).toRingHom)
    (completionResidueEquiv (𝓞 B) B (dyads j)).injective).trans (residueMap_ker _ _ _)

theorem reduce_card (j : Fin 2) : Nat.card (LocalRes j) = (dyads j).asIdeal.absNorm := by
  refine (completion_residue_card (𝓞 B) B (dyads j)).trans ?_
  rw [Ideal.absNorm_apply,Submodule.cardQuot_apply]

def locInt (j : Fin 2) (a : 𝓞 B) : Valued.integer (Adic j) :=
  ⟨algebraMap B (Adic j) (a : B),
    ((dyads j).valuedAdicCompletion_eq_valuation' _).le.trans ((dyads j).valuation_le_one a)⟩

theorem reduce_loc (j : Fin 2) (a : 𝓞 B) :
    IsLocalRing.residue _ (locInt j a) = reduce j a := rfl

theorem digit_no (j : Fin 2) (t : LocalRes j) :
    t^2+t-IsLocalRing.residue _ (locInt j (digit 5)) ≠ 0 := by
  let _ : Fintype (LocalRes j) := Fintype.ofFinite _
  rw [reduce_loc]
  exact no_residue j (reduce j) (reduce_ker j)
    ((Fintype.card_eq_nat_card).trans (reduce_card j)) t

theorem two_local (j : Fin 2) :
    (Valued.v : Valuation (Adic j) ℤᵐ⁰) 2 = exp (-1:ℤ) := by
  rw [← map_ofNat (algebraMap B (Adic j))]
  exact ((dyads j).valuedAdicCompletion_eq_valuation' _).trans (value_two j)

theorem radical_five : d 5 = (uni 5 : B) := rfl

theorem local_power (j : Fin 2) (i : Fin 9) :
    algebraMap B (Adic j) (uni i : B) ^ 86955 =
      1+2*(locInt j (digit i) : Adic j) := by
  let f := (algebraMap B (Adic j)).comp (algebraMap (𝓞 B) B)
  have h := congrArg f (digit_pow i)
  rw [map_pow,map_add,map_one,map_mul,map_ofNat] at h
  exact h

theorem sixth_non_norm (j : Fin 2) (x y : Adic j) :
    x^2 - algebraMap B (Adic j) (d 5)*y^2 ≠ -1 := by
  have hn : algebraMap B (Adic j) (d 5) ≠ 0 := by
    intro h
    have he := congrArg (algebraMap B (Adic j)) (mul_inv_cancel₀ (radical_ne 5))
    rw [map_mul,h,zero_mul,map_one] at he
    exact zero_ne_one he
  exact not_minus_odd _ (two_local j) hn (locInt j (digit 5))
    (show Odd 86955 from ⟨43477,rfl⟩) (local_power j 5) (digit_no j) x y

end UnitDistance.BinaryTower.DirectRelations
