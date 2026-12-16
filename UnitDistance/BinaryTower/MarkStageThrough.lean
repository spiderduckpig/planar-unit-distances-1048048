module

public import UnitDistance.BinaryTower.MarkStageAdic
public import UnitDistance.Upstream.Yamaguchi.SawinTotallyRealTowers.UnramifiedProPRelationRank.Radical.LocalValuationKummerDual

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

/-! The local fields bounding the breaks may be larger than the local
images of the global quotient. Upper numbering descends to those images. -/

noncomputable section
open NumberField IsDedekindDomain
open scoped Classical NumberField
namespace UnitDistance.BinaryTower.ProfileDirect.MarkStage
open Direct (B)
open DirectRelations (Support d)
open DirectRelations.Eleven (Γ Omega χ)

open ClassFieldTower.Martinet.Shafarevich
open RamificationTheory.LocalField
open scoped ValuativeRel

variable (v : HeightOneSpectrum (𝓞 B)) {H : Type} [Group H]
local notation "L" => v.adicCompletion B

local instance valuation : ValuativeRel L := finitePlaceAdicCompletionValuativeRel B v
local instance nonarch : IsNonarchimedeanLocalField L :=
  finitePlaceAdicCompletionIsNonarchimedeanLocalField B v

def Through (ρ : Γ →* H) (t : ℝ) : Prop :=
  ∃ (E : IntermediateField L (AlgebraicClosure L))
    (_ : FiniteDimensional L E) (_ : IsGalois L E),
    E.fixingSubgroup ≤ (ρ.comp (localMap v)).ker ∧
      ∀ r > t, localUpperRamificationGroup L E r = ⊥

theorem Through.map {ρ : Γ →* H} {t : ℝ} (h : Through v ρ t)
    {G : Type} [Group G] (f : H →* G) : Through v (f.comp ρ) t := by
  obtain ⟨E, hf, hg, hk, hu⟩ := h
  refine ⟨E, hf, hg, ?_, hu⟩
  intro g hmem
  change f (ρ (localMap v g)) = 1
  rw [show ρ (localMap v g) = 1 from hk hmem, map_one]

theorem local_char {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) :
    CharZero (w.adicCompletion F) :=
  charZero_of_injective_algebraMap (algebraMap F (w.adicCompletion F)).injective

theorem through_bound {K : Type} [Field K] [Algebra B K] (j : K →ₐ[B] Omega)
    [FiniteDimensional L (localField v j)] [IsGalois L (localField v j)]
    (ρ : Γ →* H) (hρ : ∀ g, ρ g = 1 ↔ ∀ x : K, g (j x) = j x)
    {t : ℝ} (h : Through v ρ t) :
    ∀ r > t, localUpperRamificationGroup L (localField v j) r = ⊥ := by
  obtain ⟨E, hf, hg, hk, hu⟩ := h
  let : CharZero L := local_char v
  rw [kernel v j ρ hρ] at hk
  exact fun r hr => upper_of_le (le_of_kernel hk) (hu r hr)

end UnitDistance.BinaryTower.ProfileDirect.MarkStage
