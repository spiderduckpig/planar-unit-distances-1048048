module

public import UnitDistance.BinaryTower.JetThreeFactor
public import UnitDistance.BinaryTower.JetFourQuotient

/-! The same interpolating map carries the lower jets together with
the allowed quartic readings. -/

@[expose] public section

namespace UnitDistance.BinaryTower.Presentation.Cycling
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

open scoped TensorProduct Classical
open Slope Slope.Weights Module Finset
noncomputable section

open NumberField GroupAugmentation
open scoped NumberField
open DirectRelations.Eleven (LocalGal)
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

variable {j : Fin 2} {d L r m n : ℕ} {C : Cut}
    {M H : Type} [Field M] [Algebra k M] [Group H] [TopologicalSpace H]
    {p : LocalGal j →ₜ* H} {f : 𝓞 Direct.B →+* M} {a : H → M} {z : H → ℕ}
    {π : ∀ i, H →* Space M d C i r}

theorem Realized.factor_jetFour [Finite H] [CharP M 2] (h : Realized j d L r C p f a z π)
    (hc : C.firstBound = true)
    (hcub : ∀ j m, label C 3 j m → weight j m < 4 → (j=0 ∧ m=2) ∨ (j=2 ∧ m=7))
    (hst : ∀ j m, label C 4 j m → weight j m < 5 →
      (j=0 ∧ m=2) ∨ (j=2 ∧ m=7) ∨ (j=4 ∧ m=27))
    (hm : 4 ≤ m) (hmn : m ≤ n) (hn : n ≤ L)
    (hsize : m*2^(Nat.card (H ⧸ (π m).ker)) ≤ n) :
    ∃ (s : (H ⧸ (π n).ker) →* (H ⧸ (π m).ker))
      (π' : (H ⧸ (π n).ker) →* Space M d C n r)
      (φ : Space M d C n r →ₐ[M] A M (H ⧸ (π m).ker)),
      (∀ g, s (QuotientGroup.mk' _ g) = QuotientGroup.mk' _ g) ∧
      (∀ g, π' (QuotientGroup.mk' _ g) = π n g) ∧
      (∀ x, φ (π' x) = delta M (s x)) ∧
      Submodule.span M (Set.range π') = ⊤ ∧
      Nonempty (DirectGrowth.Jet.Data (fun i => φ (coeR M _ (alphabet d C n r i))) (d+1)) ∧
      DirectGrowth.Jet.Three (fun i => φ (coeR M _ (alphabet d C n r i))) (d+1) ∧
      DirectGrowth.Jet.Four (fun i => φ (coeR M _ (alphabet d C n r i))) (d+1) :=
  liftFour π hst (h.kernel_le (by decide : 0 < 4) hm (hmn.trans hn))
    (h.lower 4 n (by decide) (hm.trans hmn) hn)
    (fun g => (h.linear 4 (by decide) (hm.trans (hmn.trans hn))).mem g)
    (h.factor_jetThree hc hcub (by omega) hmn hn hsize)

end

end UnitDistance.BinaryTower.Presentation.Cycling
