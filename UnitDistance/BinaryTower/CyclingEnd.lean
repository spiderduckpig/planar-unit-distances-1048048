module

public import UnitDistance.BinaryTower.CyclingStage
public import UnitDistance.BinaryTower.DirectCertified

@[expose] public section

/-! The two arithmetic stage families and the resulting unconditional planar exponent. -/
namespace UnitDistance.BinaryTower.Presentation.Cycling
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3000

open scoped TensorProduct Classical
open Slope Slope.Weights Slope.Fusion Module Finset
noncomputable section
open DirectGrowth ProfileDirect.MarkStage
open Filter

theorem first_place (l : ℕ) : HasLocalStage l 0 7 := by
  let L := CoinFive.Cover.limit l + 1
  have hz : (cut8.a : ℝ) / cut8.b ≤ cap 0 := by
    rw [cap_values]
    norm_num [cut8]
  obtain ⟨M,H,hM,hc,ha,hG,hf,hT,hi,hD,p,f,a,z,π,h⟩ :=
    realize 0 7 (by decide) cut8 hz (Nat.succ_pos _) (Nat.lt_two_pow_self (n:=L))
  exact h.stage (Nat.le_succ _) (.inl rfl) small_terms.1 cubic8 quartic8 slots8.1 test8
    (by norm_num [A8]) (by simp)

theorem second_place (l : ℕ) : HasLocalStage l 1 9 := by
  let L := CoinFive.Cover.limit l + 1
  have hz : (cut10.a : ℝ) / cut10.b ≤ cap 1 := by
    rw [cap_values]
    norm_num [cut10]
  obtain ⟨M,H,hM,hc,ha,hG,hf,hT,hi,hD,p,f,a,z,π,h⟩ :=
    realize 1 9 (by decide) cut10 hz (Nat.succ_pos _) (Nat.lt_two_pow_self (n:=L))
  exact h.stage (Nat.le_succ _) (.inr rfl) small_terms.2 cubic10 quartic10 slots10.1 test10
    (by norm_num [A10]) (by norm_num)

end

end UnitDistance.BinaryTower.Presentation.Cycling
