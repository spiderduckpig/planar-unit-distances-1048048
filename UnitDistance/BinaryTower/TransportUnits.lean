module

public import UnitDistance.BinaryTower.TransportEven
public import UnitDistance.BinaryTower.MarkStagePivot

@[expose] public section

/-! The nine actual global units and their first dyadic digits
in each completion. We retain the prescribed eleven-radical indexing
for the square roots, and reduce the digit table by the very same
residue map as the unit equation. -/
namespace UnitDistance.BinaryTower.Ramification.Compare.Transport
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section


open NumberField LocalFieldTheory RamificationTheory.LocalField IsLocalRing
open scoped ValuativeRel NumberField
open DirectRelations DirectRelations.Eleven
open Direct (B tableDigit)
open UnitDistance.MixedTower.Base (compVal compVal_apply compVal_equiv)
open UnitDistance.MixedTower.Base.Labels (uniformizer_of_exp)

variable (j : Fin 2)
local notation "K" => Adic j
local notation "Ω" => AlgebraicClosure (Adic j)
set_option quotPrecheck false
local notation "A" => (localCompleteDVF (Adic j)).valuationSubring
set_option quotPrecheck true

def toAdic : 𝓞 B →+* A :=
  ((algebraMap B K).comp (algebraMap (𝓞 B) B)).codRestrict
    (localCompleteDVF K).valuation.valuationSubring.toSubring (by
      intro x
      change (localCompleteDVF K).valuation (algebraMap B K (x:B)) ≤ 1
      rw [(compVal_equiv (dyads j)).le_one_iff_le_one,compVal_apply]
      exact (dyads j).valuation_le_one x)

def toResidue : 𝓞 B →+* ResidueField A := (residue A).comp (toAdic j)

theorem toResidue_param : toResidue j (param j) = 0 := by
  have hv : (localCompleteDVF K).valuation.IsUniformizer
      (algebraMap B K (param j : B)) := by
    apply uniformizer_of_exp (compVal (dyads j))
    rw [compVal_apply,param_value]
  exact ((localCompleteDVF K).residue_eq_zero_iff _).mpr
    (((localCompleteDVF K).mem_maximalIdeal_iff _).mpr hv.val_lt_one)

theorem dyad_card : Nat.card (ResidueField A) = 2^(2*(4+j.val)) := by
  change Nat.card (localCompleteDVF K).residueField = _
  rw [UnitDistance.MixedTower.Base.residue_card]
  fin_cases j
  · exact Direct.norm_D4
  · exact Direct.norm_D5

def adicUnit (i : Fin 9) : A := toAdic j (uni i)
def adicDigit (i : Fin 9) : A := toAdic j (digit i)

theorem adicUnit_unit (i : Fin 9) : IsUnit (adicUnit j i) := (units i).isUnit.map (toAdic j)

theorem adicUnit_pow (i : Fin 9) : adicUnit j i ^86955 = 1 + 2*adicDigit j i := by
  rw [adicUnit,adicDigit,← map_pow,digit_pow,map_add,map_one,map_mul,map_ofNat]

theorem adicUnit_root (i : Fin 9) :
    localRoot j (Fin.castAdd 2 i)^2 = algebraMap K Ω (adicUnit j i : K) := by
  rw [localRoot_sq,d,radical,Fin.append_left]
  rfl

theorem adicDigit_read {L : Type} [Field L] [CharP L 2] (v : L ≃+* ResidueField A)
    (i : Fin 9) : readDigit v (adicDigit j i) =
      (tableDigit i).ev (v.symm (toResidue j DirectRelations.X))
        (v.symm (toResidue j DirectRelations.Y)) := by
  exact digit_residue (v.symm.toRingHom.comp (toResidue j))
    (by simpa using CharP.cast_eq_zero L 2) i


end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
