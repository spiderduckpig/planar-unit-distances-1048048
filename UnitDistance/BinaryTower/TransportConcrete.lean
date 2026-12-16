module

public import UnitDistance.BinaryTower.MarkStageDifferentKernel
public import UnitDistance.BinaryTower.TransportFormula
public import UnitDistance.BinaryTower.TransportFinite
public import UnitDistance.BinaryTower.StripStableValuation

@[expose] public section

/-! Arithmetic input to the crossed-algebra construction. The
two named elements are the pole and a chosen Artin--Schreier
coordinate. Only the subgroup over the larger residue field is
needed as a finite topological group. -/
namespace UnitDistance.BinaryTower.Ramification.Compare.Transport
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section

open UnitDistance.MixedTower.Local
open LocalFieldTheory RamificationTheory RamificationTheory.LocalField
open RamificationTheory.HilbertRamification.Higher
open RamificationTheory.DiscreteValuationField
open scoped ValuativeRel
open Finset
open ValuationTheory.DiscreteValuationField


open NumberField IsLocalRing
open scoped NumberField
open DirectRelations DirectRelations.Eleven
open Slope Slope.Coordinates Slope.Coordinates.Place
open ProfileDirect.MarkStage (cap)
open UnitDistance.BinaryTower.Ramification.Local


theorem small_two (j : Fin 2) :
    Irreducible (2:(localCompleteDVF (SmallAdic j)).valuationSubring) := by
  let S := localCompleteDVF (SmallAdic j)
  let T := localCompleteDVF (Adic j)
  let : S.valuation.HasExtension T.valuation :=
    localCompleteDVFValuation_hasExtension (SmallAdic j) (Adic j)
  let : IsLocalHom (algebraMap S.valuationSubring T.valuationSubring) := integer_local S T
  apply Irreducible.of_map (f:=algebraMap S.valuationSubring T.valuationSubring)
  rw [map_ofNat]
  exact pivot_two j

theorem cap_small (j : Fin 2) : cap j < 2 := by
  rw [ProfileDirect.MarkStage.cap_values]
  fin_cases j <;> norm_num

structure Concrete (j : Fin 2) (d r : ℕ) (k : Type) [Field k]
    {M : Type} [Field M] [CharP M 2] [Algebra (ZMod 2) M] [Algebra (Laurent k) M]
    (a Y : M) (H : Subgroup Gal(M/Laurent k)) [H.Normal] [TopologicalSpace H]
    (n : H → ℕ) (p : LocalGal j →ₜ* H) (f : 𝓞 Direct.B →+* M) : Prop where
  pole : ∀ σ : Gal(M/Laurent k), σ a = a
  two : IsPGroup 2 H
  one : n 1 = 0
  add : ∀ g h, n (g*h) ≡ n g + n h [MOD 2^r]
  conj : ∀ σ : Gal(M/Laurent k), ∀ g, n (MulAut.conjNormal σ g) = n g
  act : ∀ (g : H) (z : M), z^(2^((d+1)*2^r)) = z → g.val z = z^(2^((d+1)*n g))
  tick : ∃ g, n g = 1
  onto : Function.Surjective p
  bounded : Through p.toMonoidHom (cap j)
  conjugation : ∀ γ : Gal((LocalClosure j)/(SmallAdic j)), ∃ σ : Gal(M/Laurent k), ∀ g,
    p (action (SmallAdic j) (Adic j) (LocalClosure j) γ g) = MulAut.conjNormal σ (p g)
  param : f (DirectRelations.param j) = 0
  signs : ∀ g, Even (n (p g)) → ∀ i : Fin 9,
    algebraMap (ZMod 2) M ((χ (Eleven.res j g)).toAdd (Fin.castAdd 2 i)) =
      ∑ t : Fin (d+1), f (digit i)^(2^t.val) * ((p g).val Y - Y)^(2^t.val)
  translations : ∃ B : Type, ∃ (_ : Field B) (_ : Fintype B) (c : B →+* M),
    Fintype.card B = 2^(d+1) ∧ ∀ z : B, ∃ g : H, n g = 0 ∧ g.val Y - Y = c z


end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
