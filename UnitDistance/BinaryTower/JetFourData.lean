module

public import UnitDistance.BinaryTower.JetFourDescent
public import UnitDistance.BinaryTower.JetThreeLift
public import UnitDistance.BinaryTower.StripJet
public import UnitDistance.BinaryTower.CyclingTerms

/-! Transfer the quartic reading through a representation of the given finite
quotient. Agreement on the spanning group elements identifies the reading
on products of the actual alphabet in the group algebra. -/

@[expose] public section

namespace UnitDistance.BinaryTower.Presentation.Cycling
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

open scoped TensorProduct Classical
open Slope Slope.Weights Module Finset
noncomputable section

open GroupAugmentation
variable {M H U : Type} [Field M] [Algebra k M] [Group H] [Group U]
    {d n r : ℕ} {C : Cut}

theorem jetFour
    (hst : ∀ j m, label C 4 j m → weight j m < 5 →
      (j=0 ∧ m=2) ∨ (j=2 ∧ m=7) ∨ (j=4 ∧ m=27))
    (q : H →* U) (π : H →* Space M d C n r) (π₄ : U →* Space M d C 4 r)
    (φ : Space M d C n r →ₗ[M] A M U) (ψ : Space M d C n r →ₐ[M] Space M d C 4 r)
    (hs : Submodule.span M (Set.range π) = ⊤) (hφ : ∀ g, φ (π g) = delta M (q g))
    (hψ : ∀ g, ψ (π g) = π₄ (q g))
    (ht : ∀ i, ψ (coeR M _ (alphabet d C n r i)) = coeR M _ (alphabet d C 4 r i))
    (hπ : ∀ g, π₄ g - 1 ∈ layers M d C 4 r 1) :
    DirectGrowth.Jet.Four (fun i => φ (coeR M _ (alphabet d C n r i))) (d+1) := by
  obtain ⟨ρ,hk,he⟩ := Cubic.transport (layers M d C 4 r)
    (fun _ _ _ hx hy => multiply hx hy) (layer_bot M d C 4 r) q π π₄ φ ψ hs hφ hψ hπ
  intro a b c e h
  obtain ⟨l,hl⟩ := Quartic.descend (2^r) hst h
  refine ⟨(Reading.out M l).comp ρ.toLinearMap,?_,?_⟩
  · intro x hx
    rw [LinearMap.mem_ker,LinearMap.comp_apply,LinearMap.mem_ker.mp (hk hx),map_zero]
  intro i j t u
  dsimp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply]
  rw [map_mul ρ,map_mul ρ,map_mul ρ,he,he,he,he,ht,ht,ht,ht,← map_mul,← map_mul,← map_mul,
    Reading.out_single]
  simp [alphabet,hl,apply_ite (algebraMap k M)]

end

end UnitDistance.BinaryTower.Presentation.Cycling
