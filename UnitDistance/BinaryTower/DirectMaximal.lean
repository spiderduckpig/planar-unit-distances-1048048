module

public import UnitDistance.BinaryTower.DirectPrescribe
public import UnitDistance.BinaryTower.DirectGlobalRank
public import UnitDistance.BinaryTower.DirectDyadicPair

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

/-! There is at most one relation in a minimal pro-2 presentation over
the actual degree-eighteen field, before imposing the local quotients
or the two Frobenius squares. -/

noncomputable section
open WithZero NumberField IsDedekindDomain
open scoped NumberField
open UnitDistance.MixedTower.Relations

namespace UnitDistance.BinaryTower.DirectRelations

open scoped Classical
open ClassFieldTower.Cohomology
open Direct

set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

abbrev Maximal := Global B Support

theorem one_relation :
    FiniteDimensional (ZMod 2) (continuousCohomologyZModPLifted 2 Maximal 2) ∧
      Module.finrank (ZMod 2) (continuousCohomologyZModPLifted 2 Maximal 2) ≤ 1 := by
  have h := rank_le B Support (Finset.univ.image dyads)
    (fun v => by simp [Support,Set.mem_range]) (Finset.univ_nonempty.image _)
    (prescribed B Support outside_dyads classNumber_odd)
  rw [Finset.card_image_of_injective _ dyads_injective,Finset.card_univ,Fintype.card_fin] at h
  exact h

end UnitDistance.BinaryTower.DirectRelations
