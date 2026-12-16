module

public import UnitDistance.BinaryTower.MarkStageClassesField
public import UnitDistance.BinaryTower.DirectObstruction

@[expose] public section

/-! Square-class bounds at the degree-eight and degree-ten dyadic completions. -/

noncomputable section
namespace UnitDistance.BinaryTower.ProfileDirect.MarkStage

open DirectRelations LocalFieldTheory UnitDistance.MixedTower.Base
open scoped ValuativeRel

set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem dyadic_square_classes (j : Fin 2) :
    Finite ((Adic j)ˣ ⧸ (powMonoidHom 2 : (Adic j)ˣ →* (Adic j)ˣ).range) ∧
    Nat.card ((Adic j)ˣ ⧸ (powMonoidHom 2 : (Adic j)ˣ →* (Adic j)ˣ).range) ≤
      2 ^ ((![8, 10] : Fin 2 → ℕ) j + 2) := by
  let F := localCompleteDVF (Adic j)
  have ht : F.valuation.IsUniformizer 2 :=
    Labels.uniformizer_of_exp (compVal (dyads j)) (two_local j)
  have hc : Nat.card F.residueField = 2 * (![127, 511] : Fin 2 → ℕ) j + 2 := by
    rw [show Nat.card F.residueField = (dyads j).asIdeal.absNorm from residue_card (dyads j)]
    fin_cases j
    · exact Direct.norm_D4
    · exact Direct.norm_D5
  obtain ⟨hf, hb⟩ := DyadicClasses.count F ht _ hc
  refine ⟨hf, hb.trans ?_⟩
  rw [hc]
  fin_cases j <;> decide

theorem dyadic_square_classes_finite (j : Fin 2) :
    Finite ((Adic j)ˣ ⧸ (powMonoidHom 2 : (Adic j)ˣ →* (Adic j)ˣ).range) :=
  (dyadic_square_classes j).1

theorem dyadic_square_classes_card (j : Fin 2) :
    Nat.card ((Adic j)ˣ ⧸ (powMonoidHom 2 : (Adic j)ˣ →* (Adic j)ˣ).range) ≤
      2 ^ ((![8, 10] : Fin 2 → ℕ) j + 2) :=
  (dyadic_square_classes j).2

end UnitDistance.BinaryTower.ProfileDirect.MarkStage
