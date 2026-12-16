module

public import UnitDistance.BinaryTower.StripJetExtension
public import UnitDistance.BinaryTower.DirectJetLaw

/-! Jet coordinates on the finite local quotient. The spanning
condition transfers the degree-one observations to the specified
global group algebra map. -/

@[expose] public section

namespace UnitDistance.BinaryTower.Presentation.Cycling
set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 3000

open scoped TensorProduct Classical
open Slope Slope.Weights Module Finset
noncomputable section

open GroupAugmentation
open DirectGrowth.Jet (extend Data)

variable {M H U : Type} [Field M] [Algebra k M] [CharP M 2] [Group H] [Group U]
  {d n r : ℕ} {C : Cut}

namespace Reading

theorem scalar_one (hc : C.firstBound = true) (hu : IsPGroup 2 U)
    (π₂ : U →* Space M d C 2 r) (g : U) : ε M d C (2^r) (π₂ g) = 1 := by
  let e : Space M d C 2 r →* M :=
    { toFun := ε M d C (2^r)
      map_one' := ε_one M d C (2^r)
      map_mul' := fun a b => (laws_ext hc 0 1 (by simp) a b).1 }
  obtain ⟨m,hm⟩ := hu g
  change e (π₂ g) = 1
  apply iterateFrobenius_inj M 2 m
  rw [map_one,iterateFrobenius_def,← map_pow,← map_pow,hm,map_one,map_one]

theorem additive (hc : C.firstBound = true) (hu : IsPGroup 2 U)
    (π₂ : U →* Space M d C 2 r) (i : ℕ) (g h : U) :
    tangent M d C (2^r) i (π₂ (g*h)) =
      tangent M d C (2^r) i (π₂ g) + tangent M d C (2^r) i (π₂ h) := by
  rw [map_mul,tangent,(laws_ext hc 0 1 (by simp) (π₂ g) (π₂ h)).2.1,
    scalar_one hc hu π₂,scalar_one hc hu π₂,one_mul,mul_one,add_comm]

theorem cross (hc : C.firstBound = true) (hu : IsPGroup 2 U)
    (π₂ : U →* Space M d C 2 r) (i j : ℕ) (hij : i % (d+1) ≠ j % (d+1)) :
    ∃ c : U → M, DirectGrowth.Jet.Product c
      (fun g => tangent M d C (2^r) i (π₂ g)) (fun g => tangent M d C (2^r) j (π₂ g)) := by
  have he : idx d i ≠ idx d j := fun hh => hij (congrArg Fin.val hh)
  refine ⟨fun g => out M (mixed d C (2^r) hc _ _ he) (π₂ g),?_⟩
  intro g h
  dsimp only
  rw [map_mul,(laws_ext hc _ _ he (π₂ g) (π₂ h)).2.2,scalar_one hc hu π₂,
    scalar_one hc hu π₂,one_mul,mul_one,add_comm (out M _ (π₂ h)) (out M _ (π₂ g))]

omit [Algebra k M] [CharP M 2] in
theorem spanning {V : Type} [AddCommGroup V] [Module M V] (q : H →* U) (π : H → V)
    (φ : V →ₗ[M] A M U) (f : V →ₗ[M] M) (α : U → M)
    (hs : Submodule.span M (Set.range π) = ⊤)
    (hφ : ∀ g, φ (π g) = delta M (q g)) (hf : ∀ g, f (π g) = α (q g)) (x : V) :
    extend α (φ x) = f x := by
  have hx : x ∈ Submodule.span M (Set.range π) := by rw [hs]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,rfl⟩ := hx
    rw [hφ,DirectGrowth.Jet.value,hf]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,map_add,map_add,hx,hy]
  | smul t x _ hx => rw [map_smul,map_smul,map_smul,hx]

end Reading

open Reading (tangent)

def jetData (hc : C.firstBound = true) (hu : IsPGroup 2 U) (q : H →* U)
    (π : H →* Space M d C n r) (π₂ : U →* Space M d C 2 r)
    (φ : Space M d C n r →ₗ[M] A M U) (ψ : Space M d C n r →ₐ[M] Space M d C 2 r)
    (hs : Submodule.span M (Set.range π) = ⊤) (hφ : ∀ g, φ (π g) = delta M (q g))
    (hψ : ∀ g, ψ (π g) = π₂ (q g))
    (ht : ∀ i, ψ (coeR M _ (alphabet d C n r i)) = coeR M _ (alphabet d C 2 r i)) :
    Data (fun i => φ (coeR M _ (alphabet d C n r i))) (d+1) where
  α i g := tangent M d C (2^r) i (π₂ g)
  add := Reading.additive hc hu π₂
  cross := Reading.cross hc hu π₂
  tangent i j := by
    refine (Reading.spanning q π φ ((tangent M d C (2^r) i).comp ψ.toLinearMap)
      (fun g => tangent M d C (2^r) i (π₂ g)) hs hφ ?_ _).trans ?_
    · intro g
      rw [LinearMap.comp_apply,AlgHom.toLinearMap_apply,hψ]
    rw [LinearMap.comp_apply,AlgHom.toLinearMap_apply,ht]
    exact Reading.tangent_alpha M d C (2^r) i j

end
end UnitDistance.BinaryTower.Presentation.Cycling
