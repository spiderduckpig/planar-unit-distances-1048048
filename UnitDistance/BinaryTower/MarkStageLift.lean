module

public import UnitDistance.BinaryTower.MarkStageStable
public import UnitDistance.Sqrt241.Tower.ConjugationTransport

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

/-! Transport admissible fields through complex conjugation, as in
MixedTower.Base.Conjugation.Absolute. Here only primes above 2 are allowed. -/

noncomputable section
open NumberField IsDedekindDomain
open scoped Classical NumberField
namespace UnitDistance.BinaryTower.ProfileDirect.MarkStage
open Direct (B)
open DirectRelations (Support d)
open DirectRelations.Eleven (Γ Omega χ)

open NumberField.ComplexEmbedding
open UnitDistance.Sqrt241.Tower UnitDistance.Sqrt241.ProP

theorem support_stable (τ : B ≃+* B) :
    ∀ v w : HeightOneSpectrum (𝓞 B),
      (∀ x : 𝓞 B, x ∈ v.asIdeal ↔ RingOfIntegers.mapRingEquiv τ x ∈ w.asIdeal) →
        w ∉ Support → v ∉ Support := by
  intro v w hvw hw hv
  apply DirectRelations.outside_dyads hw
  have h : (2 : 𝓞 B) ∈ v.asIdeal := by
    rw [← Ideal.span_singleton_le_iff_mem, Direct.two_B]
    obtain ⟨i,rfl⟩ := hv
    fin_cases i
    · exact Ideal.mul_le_left
    · exact Ideal.mul_le_right
  have hm := (hvw 2).mp h
  rwa [map_ofNat] at hm

theorem stable_omega {τ₀ : B ≃+* B} {τ : AlgebraicClosure B ≃+* AlgebraicClosure B}
    (h : IsSemilinearOver τ₀ τ) {x : AlgebraicClosure B} (hx : x ∈ Omega) :
    τ x ∈ Omega := by
  have : Nonempty (FinitePExtension B 2 Support) := ⟨FinitePExtension.bot B 2 Support⟩
  have he := IntermediateField.coe_iSup_of_directed (FinitePExtension.directed B 2 Support)
  change x ∈ ((⨆ E : FinitePExtension B 2 Support, E.val.toIntermediateField :
    IntermediateField B (AlgebraicClosure B)) : Set (AlgebraicClosure B)) at hx
  rw [he,Set.mem_iUnion] at hx
  obtain ⟨E,hE⟩ := hx
  have := E.val.finiteDimensional
  have := E.val.isGalois
  let E' : FinitePExtension B 2 Support :=
    ⟨{ toIntermediateField := mapSemilinear h E.val.toIntermediateField
       finiteDimensional := finiteDimensional_mapSemilinear h _
       isGalois := isGalois_mapSemilinear h _ },
      isPGroup_mapSemilinear h _ E.property.1,
      isUnramifiedAtFinitePlacesOutside_mapSemilinear h _ (support_stable τ₀) E.property.2⟩
  exact le_maximalProPOutside E' (apply_mem_mapSemilinear h hE)

theorem extend_involution {k : Type} [Field k] [NumberField k] {k₀ : Type} [Field k₀]
    [Algebra k₀ k] (a : Gal(k/k₀)) (h : ∃ ψ : k →+* ℂ, IsConj ψ a) :
    ∃ J : Gal(AlgebraicClosure k/ℚ), (∀ x, J (J x) = x) ∧
      ∀ x : k, J (algebraMap k _ x) = algebraMap k _ (a x) := by
  obtain ⟨ψ,hψ⟩ := h
  let : Algebra k ℂ := ψ.toAlgebra
  let f : AlgebraicClosure k →ₐ[k] ℂ := IsAlgClosed.lift
  have hf (y : k) : f.toRingHom (algebraMap k _ y) = ψ y := f.commutes y
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure k) :=
    Algebra.IsAlgebraic.trans ℚ k (AlgebraicClosure k)
  have : IsGalois ℚ (AlgebraicClosure k) := by constructor
  obtain ⟨ν,hν⟩ := exists_comp_symm_eq_of_comp_eq (k := ℚ) f.toRingHom
    (conjugate f.toRingHom) (RingHom.ext_rat _ _)
  let J : Gal(AlgebraicClosure k/ℚ) := ν.symm
  have hc : IsConj f.toRingHom J := hν.symm
  have hs (x : AlgebraicClosure k) : J (J x) = x := isConj_apply_apply hc x
  have hb (x : k) : J (algebraMap k _ x) = algebraMap k _ (a x) := by
    apply f.toRingHom.injective
    rw [hc.eq,hf,hf,hψ.eq]
  exact ⟨J,hs,hb⟩

theorem lift_exists (h : ∃ ψ : B →+* ℂ, IsConj ψ Direct.j) : Nonempty Lift := by
  obtain ⟨J,hs,hb⟩ := extend_involution (k := B) (k₀ := Direct.A) Direct.j h
  have hm {x : AlgebraicClosure B} (hx : x ∈ Omega) : J x ∈ Omega :=
    stable_omega (τ₀ := Direct.j.toRingEquiv) (τ := J.toRingEquiv) hb hx
  let R : Omega ≃+* Omega :=
    { toFun x := ⟨J x,hm x.property⟩
      invFun x := ⟨J x,hm x.property⟩
      left_inv x := Subtype.ext (hs x)
      right_inv x := Subtype.ext (hs x)
      map_mul' x y := Subtype.ext (map_mul J (x : AlgebraicClosure B) y)
      map_add' x y := Subtype.ext (map_add J (x : AlgebraicClosure B) y) }
  exact ⟨⟨R,fun x => Subtype.ext (hs x),fun x => Subtype.ext (hb x)⟩⟩

end UnitDistance.BinaryTower.ProfileDirect.MarkStage
