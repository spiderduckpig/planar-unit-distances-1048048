module

public import UnitDistance.MixedTower.Local.Artin
public import UnitDistance.LocalArtinRestriction
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.GroupTheory.Commutator.Basic

@[expose] public section

/-!
# Lifting finite Artin classes with a prescribed restriction

Existence follows by compactness applied to the full system of finite
Galois extensions. A commutator correction then imposes any desired
representative of the class at a chosen finite stage.
-/

noncomputable section

namespace UnitDistance.MixedTower.Local

open scoped ValuativeRel
open LocalFieldTheory LocalClassFieldTheory
open UnitDistance.ArithmeticProP
open IntermediateField

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

local notation "Ω" => AlgebraicClosure K
local notation "Γ" => Gal(Ω/K)

theorem artin_restrict {E F : IntermediateField K Ω} [FiniteDimensional K E]
    [IsGalois K E] [FiniteDimensional K F] [IsGalois K F]
    (h : E ≤ F) (u : Kˣ) (σ : Γ)
    (hs : Abelianization.of (AlgEquiv.restrictNormalHom F σ) = localArtinMonoidHom K F u) :
    Abelianization.of (AlgEquiv.restrictNormalHom E σ) = localArtinMonoidHom K E u := by
  let : Algebra E F := (IntermediateField.inclusion h).toAlgebra
  have : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq (congrFun rfl)
  have : IsScalarTower E F Ω := IsScalarTower.of_algebraMap_eq (congrFun rfl)
  rw [IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply E F, ← Abelianization.map_of,
    hs, localArtinMonoidHom_abelianized_restrict_tower K E F]

theorem exists_hasArtin [CharZero K] (u : Kˣ) : ∃ σ : Γ, HasArtin K σ u := by
  let C (E : FiniteGaloisIntermediateField K Ω) : Set Γ :=
    {σ | Abelianization.of (AlgEquiv.restrictNormalHom E σ) = localArtinMonoidHom K E u}
  have hd : Directed (· ⊇ ·) C := by
    intro E F
    refine ⟨E ⊔ F, ?_, ?_⟩
    · intro σ hs
      exact artin_restrict (E := E.toIntermediateField) (F := (E ⊔ F).toIntermediateField)
        le_sup_left u σ hs
    · intro σ hs
      exact artin_restrict (E := F.toIntermediateField) (F := (E ⊔ F).toIntermediateField)
        le_sup_right u σ hs
  have hn (E : FiniteGaloisIntermediateField K Ω) : (C E).Nonempty := by
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (commutator Gal(E/K)) (localArtinMonoidHom K E u)
    obtain ⟨σ, hs⟩ := AlgEquiv.restrictNormalHom_surjective Ω g
    refine ⟨σ, ?_⟩
    change Abelianization.of (AlgEquiv.restrictNormalHom E σ) = _
    rw [hs]
    exact hg
  have hc (E : FiniteGaloisIntermediateField K Ω) : IsClosed (C E) := by
    let S : Set Gal(E/K) := {g | Abelianization.of g = localArtinMonoidHom K E u}
    exact (Set.toFinite S).isClosed.preimage
      (InfiniteGalois.restrictNormalHom_continuous E.toIntermediateField)
  obtain ⟨σ,hσ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
    hd hn (fun E => (hc E).isCompact) hc
  exact ⟨σ, fun E _ _ => Set.mem_iInter.mp hσ (FiniteGaloisIntermediateField.mk E)⟩

theorem HasArtin.mul_commutator {u : Kˣ} {σ τ : Γ}
    (hσ : HasArtin K σ u) (hτ : τ ∈ commutator Γ) : HasArtin K (σ*τ) u := by
  intro E _ _
  have he := Abelianization.commutator_subset_ker
    (Abelianization.of.comp (AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) E)) hτ
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply] at he
  rw [map_mul, map_mul, he, mul_one, hσ E]

theorem exists_hasArtin_restrict [CharZero K] (u : Kˣ)
    (E : IntermediateField K Ω) [FiniteDimensional K E] [IsGalois K E] (g : Gal(E/K))
    (hg : Abelianization.of g = localArtinMonoidHom K E u) :
    ∃ σ : Γ, HasArtin K σ u ∧ AlgEquiv.restrictNormalHom E σ = g := by
  obtain ⟨σ,hσ⟩ := exists_hasArtin u
  let r : Γ →* Gal(E/K) := AlgEquiv.restrictNormalHom E
  have hr : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective Ω
  have hm : (commutator Γ).map r = commutator Gal(E/K) := by
    unfold commutator
    rw [Subgroup.map_commutator, Subgroup.map_top, MonoidHom.range_eq_top.mpr hr]
  have hk : (r σ)⁻¹ * g ∈ (commutator Γ).map r := by
    rw [hm, ← Abelianization.ker_of, MonoidHom.mem_ker, map_mul, map_inv,
      hg, show Abelianization.of (r σ) = localArtinMonoidHom K E u from hσ E, inv_mul_cancel]
  obtain ⟨τ,hτ,ht⟩ := hk
  exact ⟨σ*τ, hσ.mul_commutator hτ, show r (σ*τ) = g by rw [map_mul, ht, mul_inv_cancel_left]⟩

end UnitDistance.MixedTower.Local

