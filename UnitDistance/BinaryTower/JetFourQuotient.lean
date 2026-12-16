module

public import UnitDistance.BinaryTower.JetFourData
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Strengthen an interpolation witness by passing the same group through
the depth-four quotient. -/

@[expose] public section

namespace UnitDistance.BinaryTower.Presentation.Cycling
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

open scoped TensorProduct Classical
open Slope Slope.Weights Module Finset
noncomputable section

open GroupAugmentation
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

variable {d m n r : ℕ} {C : Cut} {M H : Type} [Field M] [Algebra k M] [Group H]

theorem liftFour (π : ∀ i, H →* Space M d C i r)
    (hst : ∀ j m, label C 4 j m → weight j m < 5 →
      (j=0 ∧ m=2) ∨ (j=2 ∧ m=7) ∨ (j=4 ∧ m=27))
    (hk : (π m).ker ≤ (π 4).ker)
    (hl : ∃ ψ : D d C n (2^r) →ₐ[k] D d C 4 (2^r),
      ψ ∘ alphabet d C n r = alphabet d C 4 r ∧ (∀ g, expand M ψ (π n g) = π 4 g))
    (hlin : ∀ g, π 4 g - 1 ∈ layers M d C 4 r 1)
    (hfactor : ∃ (s : (H ⧸ (π n).ker) →* (H ⧸ (π m).ker))
      (π' : (H ⧸ (π n).ker) →* Space M d C n r)
      (φ : Space M d C n r →ₐ[M] A M (H ⧸ (π m).ker)),
      (∀ g, s (QuotientGroup.mk' _ g) = QuotientGroup.mk' _ g) ∧
      (∀ g, π' (QuotientGroup.mk' _ g) = π n g) ∧
      (∀ x, φ (π' x) = delta M (s x)) ∧
      Submodule.span M (Set.range π') = ⊤ ∧
      Nonempty (DirectGrowth.Jet.Data (fun i => φ (coeR M _ (alphabet d C n r i))) (d+1)) ∧
      DirectGrowth.Jet.Three (fun i => φ (coeR M _ (alphabet d C n r i))) (d+1)) :
    ∃ (s : (H ⧸ (π n).ker) →* (H ⧸ (π m).ker))
      (π' : (H ⧸ (π n).ker) →* Space M d C n r)
      (φ : Space M d C n r →ₐ[M] A M (H ⧸ (π m).ker)),
      (∀ g, s (QuotientGroup.mk' _ g) = QuotientGroup.mk' _ g) ∧
      (∀ g, π' (QuotientGroup.mk' _ g) = π n g) ∧
      (∀ x, φ (π' x) = delta M (s x)) ∧
      Submodule.span M (Set.range π') = ⊤ ∧
      Nonempty (DirectGrowth.Jet.Data (fun i => φ (coeR M _ (alphabet d C n r i))) (d+1)) ∧
      DirectGrowth.Jet.Three (fun i => φ (coeR M _ (alphabet d C n r i))) (d+1) ∧
      DirectGrowth.Jet.Four (fun i => φ (coeR M _ (alphabet d C n r i))) (d+1) := by
  obtain ⟨s,π',φ,hs,hπ',hφ,hspan,hdata,hthree⟩ := hfactor
  refine ⟨s,π',φ,hs,hπ',hφ,hspan,hdata,hthree,?_⟩
  let π₄ := QuotientGroup.lift (π m).ker (π 4) hk
  obtain ⟨ψ,hψ,hψ'⟩ := hl
  refine jetFour hst s π' π₄ φ.toLinearMap (expand M ψ) hspan hφ ?_ ?_ ?_
  · intro x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (π n).ker x
    rw [hπ',hs]
    exact hψ' g
  · intro i
    exact congrArg (coeR M _) (congrFun hψ i)
  · intro x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (π m).ker x
    exact hlin g

end

end UnitDistance.BinaryTower.Presentation.Cycling
