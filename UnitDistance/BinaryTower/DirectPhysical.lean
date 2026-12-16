module

public import UnitDistance.BinaryTower.DirectLayers
public import UnitDistance.BinaryTower.DirectSignature

@[expose] public section

/-! Choose the real place of the degree-nine field. A lift of the base
involution suffices to produce complex conjugation on any Galois stage. -/
namespace UnitDistance.BinaryTower.ProfileDirect
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open NumberField NumberFieldAnalysis NumberField.ComplexEmbedding
open scoped Classical
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Direct (A B j)
open ProfileSix (forget)

theorem base_place : ∃ ψ : B →+* ℂ, IsConj ψ j := by
  have hr : 0 < InfinitePlace.nrRealPlaces A := by rw [Direct.signature_A.1]; decide
  obtain ⟨⟨w,f,hf,_⟩⟩ := Fintype.card_pos_iff.mp hr
  let ψ := ComplexEmbedding.lift B f
  have he : ψ.comp (algebraMap A B) = (conjugate ψ).comp (algebraMap A B) := by
    rw [conjugate_comp,show ψ.comp (algebraMap A B) = f from lift_comp_algebraMap _ _,
      ComplexEmbedding.isReal_iff.mp hf]
  obtain ⟨σ,hσ⟩ := exists_comp_symm_eq_of_comp_eq ψ (conjugate ψ) he
  have hc : IsConj ψ σ.symm := hσ.symm
  have hcard : Nat.card Gal(B/A) = 2 :=
    (IsGalois.card_aut_eq_finrank A B).trans (Algebra.IsQuadraticExtension.finrank_eq_two A B)
  rw [Nat.card_eq_two_iff' 1] at hcard
  have hj := ExistsUnique.unique hcard
    ((isConj_ne_one_iff hc).mpr <| IsTotallyComplex.complexEmbedding_not_isReal ψ) Direct.j_ne
  exact ⟨ψ,hj ▸ hc⟩

variable {K : Type} [Field K] [NumberField K] [Algebra B K] [IsGalois B K]

theorem physical {τ : Gal(K/ℚ)} (ht : Restricts τ) :
    ∃ (φ : K →+* ℂ) (c : Gal(K/ℚ)), IsConj φ c ∧ Restricts c := by
  obtain ⟨ψ,hψ⟩ := base_place
  let φ := ComplexEmbedding.lift K ψ
  have he : (φ.comp τ).comp (algebraMap B K) = (conjugate φ).comp (algebraMap B K) := by
    apply RingHom.ext
    intro x
    change φ (τ (algebraMap B K x)) = star (φ (algebraMap B K x))
    rw [ht]
    unfold φ
    rw [lift_algebraMap_apply,lift_algebraMap_apply,hψ.eq]
  obtain ⟨g,hg⟩ := exists_comp_symm_eq_of_comp_eq (φ.comp τ) (conjugate φ) he
  refine ⟨φ,τ * forget B K g.symm,hg.symm,?_⟩
  intro x
  change τ (g.symm (algebraMap B K x)) = _
  rw [g.symm.commutes,ht]

end

end UnitDistance.BinaryTower.ProfileDirect
