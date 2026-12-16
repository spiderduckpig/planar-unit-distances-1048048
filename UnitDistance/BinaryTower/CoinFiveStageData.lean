module

public import UnitDistance.BinaryTower.CoinFiveStageRows

@[expose] public section

/-! It suffices to produce the two local row spaces at any sufficiently
deep stage. The stage can be selected before imposing a size bound. -/
namespace UnitDistance.BinaryTower.ProfileDirect.MarkStage
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
set_option backward.privateInPublic true
noncomputable section

open DirectRelations.Eleven (Γ χ Presentation)
open UnitDistance.MixedTower.Groups (sourceGen)
open CoinFive.Cover
open GroupAugmentation
open SixGrowth (positive Character)
local notation "k" => ZMod 2

attribute [local instance] finite galois number

theorem stage_rows (ℓ : Fin 2 → Set Γ) (P : Presentation)
    (hl : Unchanged ℓ) (ha : Aligned ℓ P) {n l : ℕ} (h : n ≤ l+1)
    (provide : ∀ (q : Global ℓ →ₜ* StageGal ℓ P l) (hq : Function.Surjective q)
        (c : Fin 9 → Character (StageGal ℓ P l)),
      q.toMonoidHom.ker = level (Global ℓ) (l+1) →
      (∀ i g, (c i).val (q (quotient ℓ g)) = (χ g).toAdd (Fin.castAdd 2 i)) →
      ∃ M, Nat.card (StageGal ℓ P l) ≤ M ∧ n ≤ M ∧
        ∀ j, Nonempty (LocalRows ℓ P q hq c M j) ∧
          (j = 0 → ∀ v : Fin 9 → StageGal ℓ P l, Subgroup.closure (Set.range v) = ⊤ →
            CoinFive.DualUnits c v → Nonempty (CoinFive.Rows v 8))) :
    ∃ M, Nonempty (DirectGrowth.Rows (StageGal ℓ P l) n M) := by
  obtain ⟨q,c,hq,hk,_,hv,hdual,hc⟩ := stage_data ℓ P l hl ha
  obtain ⟨M,hm,hn,r⟩ := provide q hq c hk hc
  have hm' : Antitone (level (Global ℓ)) := antitone_nat_of_succ_le (level_le _)
  exact ⟨M,⟨global_rows ℓ P q hq c (hk.le.trans (hm' h)) hc hm hn
    ⟨nine ℓ P q,(r 0).2 rfl _ hv hdual⟩ (r 0).1.some (r 1).1.some⟩⟩

end
end UnitDistance.BinaryTower.ProfileDirect.MarkStage
