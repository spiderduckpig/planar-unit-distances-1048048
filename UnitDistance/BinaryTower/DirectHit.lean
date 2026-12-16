module

public import UnitDistance.BinaryTower.DirectDiagonal
public import UnitDistance.MixedTower.Relations.Factor

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

/-! A local relation that also holds in the full global group normally
generates the global kernel if its sign has no cyclic quartic lift.
The argument keeps arbitrary local and global images simultaneously. -/

noncomputable section
open WithZero NumberField IsDedekindDomain
open scoped NumberField
open UnitDistance.MixedTower.Relations

namespace UnitDistance.BinaryTower.DirectRelations

open ProCGroups ProCGroups.ProC ProCGroups.Generation ProCGroups.FiniteGeneration
open ProCGroups.Presentations
open ClassFieldTower.ProP ClassFieldTower.Cohomology
open Direct (B)
open Octic
open UnitDistance.MixedTower.Groups (Source sourceGen)
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

namespace Eleven

open ClassTwo
namespace Presentation

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    [CharZero Ω] {u : K} {r : Ω}
    {W Y : Type} [Group W] [TopologicalSpace W] [CompactSpace W]
    [Group Y] [TopologicalSpace Y] [T2Space Y]

theorem simultaneous_generator (P : Presentation) (i : Fin 11)
    (hr : r^2 = algebraMap K Ω u) (hr0 : r ≠ 0)
    (hn : ∀ a b : K, a^2-u*b^2 ≠ -1)
    (ρ : Gal(Ω/K) →ₜ* Γ) (δ : Gal(Ω/K) →ₜ* Y)
    (L : W →ₜ* Source) (D : W →ₜ* Y)
    (he : ∀ σ, ∃ w, P.π (L w) = ρ σ ∧ D w = δ σ)
    (hz : ∀ σ, (χ (ρ σ)).toAdd i = 0 ↔ σ r = r) :
    ∃ w, D w = 1 ∧ P.π (L w) = 1 ∧ (P.readDiag i (L w)).central = 1 ∧
      closedNormalClosure ({L w} : Set Source) = P.π.toMonoidHom.ker := by
  let f := (P.π.comp L).prod D
  let g := ρ.prod δ
  let p := (P.readDiag i).comp L
  have hs (σ : Gal(Ω/K)) : ∃ w, f w = g σ := by
    obtain ⟨w,h1,h2⟩ := he σ
    exact ⟨w,Prod.ext h1 h2⟩
  by_contra h
  have hk (w : W) (hw : f w = 1) : p w = 1 := by
    have h1 : P.π (L w) = 1 := congrArg Prod.fst hw
    have h2 : D w = 1 := congrArg Prod.snd hw
    have h3 : (P.readDiag i (L w)).central ≠ 1 :=
      fun hh => h ⟨w,h2,h1,hh,P.normally i (L w) h1 hh⟩
    apply GroupModel.ext
    · change (P.readDiag i (L w)).base = 0
      rw [P.read_base,h1,map_one]
      rfl
    · exact (show ∀ z : ZMod 2, z ≠ 1 → z = 0 by decide +kernel) _ h3
  obtain ⟨τ,hτ⟩ := pullback f g p hs hk
  have hb (σ : Gal(Ω/K)) : (τ σ).base = (χ (ρ σ)).toAdd := by
    obtain ⟨w,hw⟩ := hs σ
    rw [hτ σ w hw]
    exact (P.read_base i (L w)).trans
      (congrArg (fun x => (χ x).toAdd) (show P.π (L w) = ρ σ from congrArg Prod.fst hw))
  have hc : Continuous (fun σ => (τ σ).central) :=
    (continuous_of_discreteTopology (f:=fun x : Diag i => x.central)).comp τ.continuous
  obtain ⟨a,b,hab⟩ := carry_norm hr hr0 (fun σ => (χ (ρ σ)).toAdd i)
    (fun σ => (τ σ).central) hc hz (by
      intro s t
      rw [map_mul,GroupModel.mul_central,hb,hb]
      rfl)
  exact hn a b hab

end Presentation
end Eleven

end UnitDistance.BinaryTower.DirectRelations
