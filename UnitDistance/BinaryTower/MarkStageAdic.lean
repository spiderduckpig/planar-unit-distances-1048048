module

public import UnitDistance.BinaryTower.MarkStageUpper
public import UnitDistance.Upstream.Yamaguchi.SawinTotallyRealTowers.UnramifiedProPRelationRank.Radical.FinitePlaceDecompositionAdicEquiv

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

/-! Decomposition and a kernel comparison at an arbitrary prime.
The definitions follow MixedTower.Interface.Restriction, with the two dyads
as the entire set of allowed primes. -/

noncomputable section
open NumberField IsDedekindDomain
open scoped Classical NumberField
namespace UnitDistance.BinaryTower.ProfileDirect.MarkStage
open Direct (B)
open DirectRelations (Support d)
open DirectRelations.Eleven (Γ Omega χ)

open ClassFieldTower.Martinet.Shafarevich UnitDistance.Sqrt241.ProP

variable (v : HeightOneSpectrum (𝓞 B))

local notation "L" => v.adicCompletion B
abbrev Abs := Gal(AlgebraicClosure L/L)
abbrev embed := finitePlaceAlgebraicClosureEmbedding B v

def decomp : Abs v ≃ₜ* finitePlaceAbsoluteDecompositionGroup B v :=
  ((finitePlaceDecompositionAdicContinuousMulEquiv B v).trans
    (absoluteGaloisGroupContinuousMulEquiv L)).symm

def absolute : Abs v →ₜ* Field.absoluteGaloisGroup B :=
  (finitePlaceAbsoluteDecompositionInclusion B v).comp
    ⟨(decomp v).toMonoidHom, (decomp v).continuous⟩

abbrev localMap := (toGlobal v).toMonoidHom.comp (decomp v).toMonoidHom

theorem absolute_action (g : Abs v) (x : AlgebraicClosure B) :
    g (embed v x) = embed v ((absoluteGaloisGroupContinuousMulEquiv B (absolute v g)) x) := by
  have he := finitePlaceAlgebraicClosureEmbedding_action B v (decomp v g) x
  change ((decomp v).symm (decomp v g)) (embed v x) = _ at he
  rw [ContinuousMulEquiv.symm_apply_apply] at he
  exact he

theorem local_action (σ : Abs v) (x : Omega) :
    σ (embed v x) = embed v (localMap v σ x) := by
  rw [absolute_action]
  exact (congrArg (embed v) (absoluteToMaximalProPOutside_apply B 2 Support
    (absolute v σ) x)).symm

variable {K : Type} [Field K] [Algebra B K] {H : Type} [Group H]

abbrev localField (j : K →ₐ[B] Omega) : IntermediateField L (AlgebraicClosure L) :=
  IntermediateField.adjoin L (Set.range ((embed v).comp (Omega.val.comp j).toRingHom))

theorem kernel (j : K →ₐ[B] Omega) (ρ : Γ →* H)
    (hρ : ∀ g, ρ g = 1 ↔ ∀ x, g (j x) = j x) :
    (ρ.comp (localMap v)).ker = (localField v j).fixingSubgroup := by
  apply adjoin_kernel _ ((embed v).comp (Omega.val.comp j).toRingHom)
  intro g
  rw [MonoidHom.comp_apply,hρ]
  apply forall_congr'
  intro x
  change localMap v g (j x) = j x ↔ g (embed v (j x)) = embed v (j x)
  rw [local_action,(embed v).injective.eq_iff]
  exact Subtype.ext_iff

variable (U : OpenNormalSubgroup Γ)

theorem adic_bound [IsGalois L (localField v (field U).val)] (hv : v ∉ Support)
    (hs : (projection U (frob v hv)) ^ 2 = 1) :
    Nat.card Gal(localField v (field U).val/L) ≤ 2 := by
  let : Finite (Γ ⧸ (U : Subgroup Γ)) := finite_quotient U
  have hk := kernel v (field U).val (projection U) (fixes U)
  exact (card_le_of_kernel _ hk.le).trans
    (local_bound U v hv (decomp v).toMonoidHom hs)

end UnitDistance.BinaryTower.ProfileDirect.MarkStage
