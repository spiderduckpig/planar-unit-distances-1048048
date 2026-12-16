module

public import UnitDistance.Sqrt241.V2.Signature

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-!
# Signature of a selected subfield

Lift every embedding of K that realizes cK to all its extensions to E.
Their translates by the chosen automorphisms are disjoint if the
commutation test separates the translates on a stable subset of K.
-/

noncomputable section
open NumberField NumberField.ComplexEmbedding NumberField.InfinitePlace Module
namespace UnitDistance.MixedTower.Selective.Arithmetic
open GaloisConjugation

variable {B K E : Type} [Field B] [Field K] [NumberField K]
  [Field E] [NumberField E] [Algebra B E] [Algebra K E]
  {φ : E →+* ℂ} {c : Gal(E/ℚ)} {cK : Gal(K/ℚ)} {I : Type}

theorem card_lifts (E : Type) [Field E] [NumberField E] [Algebra K E] (cK : Gal(K/ℚ)) :
    Nat.card {ψ : E →+* ℂ // IsConj (ψ.comp (algebraMap K E)) cK} =
      Nat.card {χ : K →+* ℂ // IsConj χ cK} * finrank K E := by
  classical
  let r : (E →+* ℂ) → (K →+* ℂ) := fun ψ => ψ.comp (algebraMap K E)
  let e := Equiv.sigmaSubtypeFiberEquivSubtype r
    (p := fun ψ => IsConj (r ψ) cK) (q := fun χ => IsConj χ cK) (fun _ => Iff.rfl)
  have hf (χ : {χ : K →+* ℂ // IsConj χ cK}) :
      Fintype.card {ψ // r ψ = χ.1} = finrank K E := by
    rw [← Nat.card_eq_fintype_card]
    exact Sqrt241.V2.card_extensions χ.1
  rw [Nat.card_eq_fintype_card,← Fintype.card_congr e,Fintype.card_sigma]
  simp_rw [hf]
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card]

theorem embeddings_mul_card_le
    (hcK : ∀ x : K, c (algebraMap K E x) = algebraMap K E (cK x))
    (g : I → Gal(E/B)) (S : Set E)
    (hsub : ∀ x ∈ S, ∃ a : K, algebraMap K E a = x)
    (hstab : ∀ σ : Gal(E/B), ∀ x ∈ S, σ x ∈ S)
    (hsep : ∀ i j, (∀ x ∈ S, (g i * (g j)⁻¹) (c x) = c ((g i * (g j)⁻¹) x)) → i = j) :
    Nat.card {χ : K →+* ℂ // IsConj χ cK} * Nat.card I ≤ finrank ℚ K := by
  classical
  let X := {ψ : E →+* ℂ // IsConj (ψ.comp (algebraMap K E)) cK}
  let F (q : X × I) := q.1.1.comp (g q.2).toRingHom
  have hv (ψ : X) (x : E) (hx : x ∈ S) : ψ.1 (c x) = star (ψ.1 x) := by
    obtain ⟨a,rfl⟩ := hsub x hx
    rw [hcK]
    exact ψ.2.eq a
  have hi : Function.Injective F := by
    rintro ⟨ψ,i⟩ ⟨χ,j⟩ e
    have he (x : E) : ψ.1 ((g i * (g j)⁻¹) x) = χ.1 x := by
      have h := RingHom.congr_fun e ((g j)⁻¹ x)
      change ψ.1 (g i ((g j)⁻¹ x)) = χ.1 (g j ((g j)⁻¹ x)) at h
      simpa using h
    have hij : i = j := by
      apply hsep
      intro x hx
      apply ψ.1.injective
      rw [he,hv _ x hx,hv _ _ (hstab _ _ hx),he]
    subst j
    refine Prod.ext (Subtype.ext ?_) rfl
    ext x
    simpa using he x
  have hm := Nat.card_le_card_of_injective F hi
  change Nat.card ({ψ : E →+* ℂ // IsConj (ψ.comp (algebraMap K E)) cK} × I) ≤
    Nat.card (E →+* ℂ) at hm
  rw [Nat.card_prod,card_lifts,Nat.card_eq_fintype_card (α := E →+* ℂ),
    NumberField.Embeddings.card,← Module.finrank_mul_finrank ℚ K E,mul_right_comm] at hm
  exact Nat.le_of_mul_le_mul_right hm Module.finrank_pos

theorem signature [IsTotallyComplex K] (hc : IsConj φ c)
    (hcK : ∀ x : K, c (algebraMap K E x) = algebraMap K E (cK x))
    (hne : cK ≠ 1) (g : I → Gal(E/B)) (hI : Nat.card I = 67108864)
    (S : Set E) (hsub : ∀ x ∈ S, ∃ a : K, algebraMap K E a = x)
    (hstab : ∀ σ : Gal(E/B), ∀ x ∈ S, σ x ∈ S)
    (hsep : ∀ i j, (∀ x ∈ S, (g i * (g j)⁻¹) (c x) = c ((g i * (g j)⁻¹) x)) → i = j) :
    67108863/134217728 ≤ RelativeUnits.signatureRatio (fixedField K cK) := by
  let F := fixedField K cK
  have hv : IsConj (φ.comp (algebraMap K E)) cK := by
    ext x
    change star (φ (algebraMap K E x)) = φ (algebraMap K E (cK x))
    rw [← hcK,hc.eq]
  have h := embeddings_mul_card_le hcK g S hsub hstab hsep
  rw [← Sqrt241.V2.two_mul_nrRealPlaces_eq_card_isConj hv hne,
    absoluteDegree_eq_two_mul _ cK hv hne,hI,mul_assoc] at h
  have hr : (nrRealPlaces F : ℝ) * 67108864 ≤ finrank ℚ F := by
    have ht : nrRealPlaces F * 67108864 ≤ finrank ℚ F :=
      Nat.le_of_mul_le_mul_left h (by decide)
    exact_mod_cast ht
  have hsig : (nrRealPlaces F : ℝ) + 2 * nrComplexPlaces F = finrank ℚ F := by
    exact_mod_cast InfinitePlace.card_add_two_mul_card_eq_rank F
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  rw [RelativeUnits.signatureRatio,le_div_iff₀ hd]
  linarith only [hr,hsig]

end UnitDistance.MixedTower.Selective.Arithmetic
