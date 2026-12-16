module

public import UnitDistance.BinaryTower.DirectFrattini
public import UnitDistance.BinaryTower.DirectMaximal
public import UnitDistance.MixedTower.Relations.Presentation

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

/-! A minimal free pro-2 surjection using the eleven chosen square
classes. The Frattini lifting step follows MixedTower.Relations.Presentation. -/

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

theorem lifts_generate (x : Fin 11 → Γ)
    (hx : ∀ i, χ (x i) = Elementary.gen 11 i) :
    TopologicallyGenerates (Set.range x) := by
  let : (closedPowerCommutator 2 (Γ)).Normal := closedPowerCommutator_normal 2 _
  let e : powerCommutatorQuotient 2 (Γ) ≃* V :=
    QuotientGroup.liftEquiv _ χ_surjective χ_ker.symm
  have heval (g : Γ) : e (powerCommutatorQuotientMk 2 (Γ) g) = χ g := rfl
  have ht : TopologicallyGenerates (Set.range (Elementary.gen 11)) := by
    rw [TopologicallyGenerates,Elementary.gen_top]
    exact top_unique (Subgroup.le_topologicalClosure _)
  have hgen := topologicallyGenerates_image_of_continuousSurjective
    e.symm.toMonoidHom continuous_of_discreteTopology e.symm.surjective ht
  change TopologicallyGenerates (e.symm '' Set.range (Elementary.gen 11)) at hgen
  apply (topologicallyGenerates_iff_powerCommutatorQuotient_image
    (has_basis B Support)).mpr
  have him : e.symm '' Set.range (Elementary.gen 11) =
      powerCommutatorQuotientMk 2 (Γ) '' Set.range x := by
    rw [← Set.range_comp,← Set.range_comp]
    congr 1
    funext i
    apply e.injective
    exact (e.apply_symm_apply _).trans (hx i).symm
  rwa [him] at hgen

structure Presentation where
  π : Source →ₜ* Γ
  onto : Function.Surjective π
  minimal : π.toMonoidHom.ker ≤ closedPowerCommutator 2 Source
  gen : ∀ i, χ (π (sourceGen i)) = Elementary.gen 11 i

theorem exists_presentation : Nonempty Presentation := by
  choose x hx using fun i => χ_surjective (Elementary.gen 11 i)
  obtain ⟨π,hs,hm,hg⟩ := FiniteFreeProTwo.exists_minimal_surjection_for_generators
    (has_basis B Support) 11 x (lifts_generate x hx) generatorRank.2
  exact ⟨π,hs,hm,fun i => by rw [hg,hx]⟩


end Eleven

end UnitDistance.BinaryTower.DirectRelations
