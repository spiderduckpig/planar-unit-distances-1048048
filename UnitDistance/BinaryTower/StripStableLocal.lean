module

public import UnitDistance.BinaryTower.StripStableRank
public import UnitDistance.BinaryTower.StripStableMarks

/-! A subgroup of the absolute Galois group stable under conjugation
over the smaller completion maps to a set preserved up to conjugacy. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 550000

noncomputable section
open NumberField IsDedekindDomain
open scoped Classical NumberField
namespace UnitDistance.BinaryTower.ProfileDirect.MarkStage
open Direct (A B)
open DirectRelations (Support)
open DirectRelations.Eleven (Γ Omega)

open Transport
open DirectRelations (SmallAdic Adic LocalClosure dyad_fixed involution_fixed)
open DirectRelations.Eleven (LocalGal res)
open scoped UnitDistance.BinaryTower.DirectRelations
open UnitDistance.MixedTower.Local (action action_spec)

namespace Transport
variable (j : Fin 2)

def liftLocal : Gal(LocalClosure j/SmallAdic j) where
  toRingEquiv := localClosureJ _ _ (dyad_fixed j)
  commutes' x := by
    change localClosureJ _ _ (dyad_fixed j) (algebraMap (SmallAdic j) (LocalClosure j) x) = _
    rw [IsScalarTower.algebraMap_apply (SmallAdic j) (Adic j) (LocalClosure j),
      localClosureJ_base]
    exact congrArg (algebraMap (Adic j) (LocalClosure j)) (involution_fixed j x)

theorem lift_action (g : LocalGal j) :
    UnitDistance.MixedTower.Local.action (SmallAdic j) (Adic j) (LocalClosure j) (liftLocal j) g =
      aut _ _ (dyad_fixed j) g := by
  apply AlgEquiv.ext
  intro x
  have h := DFunLike.congr_fun
    (action_spec (SmallAdic j) (Adic j) (LocalClosure j) (liftLocal j) g) x
  exact h

end Transport

theorem Lift.res_conjugate (C : Lift) (j : Fin 2) (x : LocalGal j) :
    IsConj (res j (UnitDistance.MixedTower.Local.action (SmallAdic j) (Adic j) (LocalClosure j) (liftLocal j) x))
      (C.action (res j x)) := by
  rw [lift_action]
  exact conjugate _ _ (dyad_fixed j) C x

theorem Lift.res_stable (C : Lift) (j : Fin 2) (N : Subgroup (LocalGal j))
    (hs : ∀ (g : Gal(LocalClosure j/SmallAdic j)) (x : LocalGal j), x ∈ N →
      UnitDistance.MixedTower.Local.action (SmallAdic j) (Adic j) (LocalClosure j) g x ∈ N)
    (x : Γ) (hx : x ∈ res j '' (N : Set (LocalGal j))) :
    ∃ z ∈ res j '' (N : Set (LocalGal j)), IsConj z (C.action x) := by
  obtain ⟨u,hu,rfl⟩ := hx
  exact ⟨_,⟨_,hs (liftLocal j) u hu,rfl⟩,C.res_conjugate j u⟩

end UnitDistance.BinaryTower.ProfileDirect.MarkStage
