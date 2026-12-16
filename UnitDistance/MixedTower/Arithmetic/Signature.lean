module

public import UnitDistance.Sqrt241.V2.Signature
public import UnitDistance.MixedTower.Witness

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 850000

/-!
# A centralizer bound without absolute normality

For every real embedding of the fixed field there are two extensions
realizing the chosen complex conjugation. Each conjugate of that
automorphism accounts for the same number of embeddings. Counting their
disjoint images suffices even if the automorphism group is small.
-/

noncomputable section
open NumberField NumberField.ComplexEmbedding NumberField.InfinitePlace Module
namespace UnitDistance.MixedTower
open GaloisConjugation

variable {K : Type} [Field K] [NumberField K]

theorem embeddings_mul_index_le (c : Gal(K/ℚ)) :
    Nat.card {ψ : K →+* ℂ // IsConj ψ c} *
      (Subgroup.centralizer ({c} : Set Gal(K/ℚ))).index ≤ finrank ℚ K := by
  classical
  let C := Subgroup.centralizer ({c} : Set Gal(K/ℚ))
  let S := {ψ : K →+* ℂ // IsConj ψ c}
  let X := Gal(K/ℚ) ⧸ C
  let f (u : S × X) : K →+* ℂ := u.1.val.comp (u.2.out⁻¹).toRingHom
  have hconj (ψ : S) (q : X) : IsConj (f (ψ,q)) (q.out * c * q.out⁻¹) := by
    ext x
    change star (ψ.val (q.out⁻¹ x)) = ψ.val (q.out⁻¹ (q.out (c (q.out⁻¹ x))))
    rw [← ψ.property.eq]
    simp
  have hinj : Function.Injective f := by
    rintro ⟨ψ,q⟩ ⟨χ,r⟩ e
    have hc := hconj ψ q
    rw [e] at hc
    have h := hc.ext (hconj χ r)
    have hqr : q = r := by
      rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' r]
      apply QuotientGroup.eq.mpr
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      have he := congrArg (fun z => q.out⁻¹ * z * r.out) h
      simpa [mul_assoc] using he.symm
    subst r
    refine Prod.ext (Subtype.ext ?_) rfl
    ext x
    have he := RingHom.congr_fun e (q.out x)
    change ψ.val (q.out⁻¹ (q.out x)) = χ.val (q.out⁻¹ (q.out x)) at he
    simpa using he
  change Nat.card S * Nat.card X ≤ _
  rw [← Nat.card_prod, ← NumberField.Embeddings.card K ℂ, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective f hinj

theorem signature [IsTotallyComplex K] {φ : K →+* ℂ} {c : Gal(K/ℚ)}
    (hc : IsConj φ c) (hc1 : c ≠ 1)
    (hindex : 67108864 ≤ (Subgroup.centralizer ({c} : Set Gal(K/ℚ))).index) :
    Witness.thetaMin ≤ RelativeUnits.signatureRatio (fixedField K c) := by
  let F := fixedField K c
  have h := (Nat.mul_le_mul_left _ hindex).trans (embeddings_mul_index_le c)
  rw [← Sqrt241.V2.two_mul_nrRealPlaces_eq_card_isConj hc hc1,
    absoluteDegree_eq_two_mul φ c hc hc1] at h
  have hr : (nrRealPlaces F : ℝ) * 67108864 ≤ finrank ℚ F := by
    have hn : nrRealPlaces F * 67108864 ≤ finrank ℚ F := by
      rw [Nat.mul_assoc] at h
      exact Nat.le_of_mul_le_mul_left h (by decide)
    exact_mod_cast hn
  have hsig : (nrRealPlaces F : ℝ) + 2 * nrComplexPlaces F = finrank ℚ F := by
    exact_mod_cast InfinitePlace.card_add_two_mul_card_eq_rank F
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  rw [RelativeUnits.signatureRatio, Witness.thetaMin, le_div_iff₀ hd]
  linarith

end UnitDistance.MixedTower
