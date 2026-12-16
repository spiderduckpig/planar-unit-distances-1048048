module

public import UnitDistance.MixedTower.Local.ArtinLifts
public import UnitDistance.MixedTower.Local.SquareClasses
public import UnitDistance.Upstream.Yamaguchi.ProCGroups.ProP.FinitePGroupMaximal
public import Mathlib.FieldTheory.Galois.Infinite

@[expose] public section

/-!
# Generation of every finite two-group image by the Artin lifts

Use a maximal subgroup of a putative counterexample. Its inverse image
cuts out a quadratic extension, whose Artin map must vanish on the four
units, contrary to surjectivity.
-/

noncomputable section

namespace UnitDistance.MixedTower.Local

open scoped ValuativeRel
open LocalFieldTheory LocalClassFieldTheory IntermediateField ClassFieldTower.ProP

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CharZero K]
  {π : K} {D : Dyadic K π} (s : Lifts D)

local notation "Ω" => AlgebraicClosure K
local notation "Γ" => Gal(Ω/K)

theorem Lifts.no_quadratic (E : IntermediateField K Ω) [FiniteDimensional K E] [IsGalois K E]
    (hc : Nat.card Gal(E/K) = 2)
    (ha : s.a ∈ E.fixingSubgroup) (hb : s.b ∈ E.fixingSubgroup)
    (hd : s.c ∈ E.fixingSubgroup) (hf : s.f ∈ E.fixingSubgroup) : False := by
  let : IsCyclic Gal(E/K) := isCyclic_of_prime_card hc
  let : IsMulCommutative Gal(E/K) := inferInstance
  have aux (σ : Γ) (u : Kˣ) (h : HasArtin K σ u) (he : σ ∈ E.fixingSubgroup) :
      localArtinMonoidHom K E u = 1 := by
    rw [← IntermediateField.restrictNormalHom_ker, MonoidHom.mem_ker] at he
    rw [← h E, he, map_one]
  have hsq (g : Abelianization Gal(E/K)) : g ^ 2 = 1 := by
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (commutator Gal(E/K)) g
    change Abelianization.of x ^ 2 = 1
    rw [← map_pow, ← hc, pow_card_eq_one', map_one]
  have hz := D.kill_all (localArtinMonoidHom K E) hsq (aux _ _ s.ha ha)
    (aux _ _ s.hb hb) (aux _ _ s.hc hd) (aux _ _ s.hf hf)
  have hone (g : Gal(E/K)) : g = 1 := by
    obtain ⟨u,hu⟩ := localArtinMonoidHom_surjective K E (Abelianization.of g)
    have hg := hu.symm.trans (hz u)
    simpa only [Abelianization.lift_apply_of, MonoidHom.id_apply, map_one] using
      congrArg (Abelianization.lift (MonoidHom.id Gal(E/K))) hg
  have : Subsingleton Gal(E/K) := ⟨fun g h => (hone g).trans (hone h).symm⟩
  have h1 : Nat.card Gal(E/K) = 1 := Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩
  omega

theorem Lifts.generates : s.Generates := by
  intro G _ _ _ _ ρ hp hρ
  by_contra hn
  obtain ⟨M,hM,hsub⟩ := (eq_top_or_exists_le_coatom _).resolve_left hn
  let : M.Normal := isCoatom_normal_of_isPGroup hp hM
  let H := M.comap ρ.toMonoidHom
  have hop : IsOpen (H : Set Γ) := (isOpen_discrete (M : Set G)).preimage ρ.continuous
  let Hc : ClosedSubgroup Γ := ⟨H,H.isClosed_of_isOpen hop⟩
  let E := IntermediateField.fixedField H
  have he : E.fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField Hc
  let : FiniteDimensional K E :=
    (InfiniteGalois.isOpen_iff_finite E).mp (by rw [he]; exact hop)
  let : IsGalois K E :=
    (InfiniteGalois.normal_iff_isGalois E).mp (by rw [he]; infer_instance)
  have hc : Nat.card Gal(E/K) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, IntermediateField.finrank_eq_fixingSubgroup_index,
      he, Subgroup.index_comap_of_surjective _ hρ]
    exact card_quotient_eq_prime_of_isCoatom_isPGroup hp hM
  apply s.no_quadratic E hc
  all_goals
    rw [he]
    apply hsub
    apply Subgroup.subset_closure
    simp

end UnitDistance.MixedTower.Local

