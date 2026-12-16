module

public import UnitDistance.BinaryTower.NoInertia
public import UnitDistance.MixedTower.Selective.Arithmetic.Signature

@[expose] public section

/-! From many translates of conjugation to the signature and degree
bounds. Only the specified number of distinct translates is required. -/
namespace UnitDistance.BinaryTower.ProfileSix
open NumberField NumberField.ComplexEmbedding NumberField.InfinitePlace
open UnitDistance.GaloisConjugation UnitDistance.NumberFieldAnalysis
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2600000
noncomputable section

variable {K : Type} [Field K] [NumberField K] {φ : K →+* ℂ} {c : Gal(K/ℚ)}

/-- The restriction of c as an automorphism over its fixed field.
See also Sqrt241.V2.fixedAut. -/
def overFixed (c : Gal(K/ℚ)) : K ≃ₐ[fixedField K c] K :=
  { c.toRingEquiv with commutes' := fun x => generator_fixes c x }

theorem overFixed_ne (hc : c ≠ 1) : overFixed c ≠ 1 := by
  intro he
  apply hc
  ext x
  exact congrArg (fun e : K ≃ₐ[fixedField K c] K => e x) he

theorem totally_complex (x : K) (hx : x^2 = -1) : IsTotallyComplex K := by
  refine ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.mp ?_⟩
  intro hr
  have h := InfinitePlace.isReal_iff.mp hr
  have he := congrArg h.embedding hx
  simp only [map_pow,map_neg,map_one] at he
  nlinarith [sq_nonneg (h.embedding x)]

theorem negates_i (hc : IsConj φ c) (x : K) (hx : x^2 = -1) :
    c x = -x := by
  have h : (φ x)^2 = Complex.I^2 := by rw [← map_pow,hx,map_neg,map_one,Complex.I_sq]
  apply φ.injective
  rw [hc.eq,map_neg]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with he|he <;> simp [he]

theorem conj_ne (hc : IsConj φ c) (x : K) (hx : x^2 = -1) : c ≠ 1 := by
  intro he
  have hh := negates_i hc x hx
  rw [he,AlgEquiv.one_apply] at hh
  have hz : x = 0 := by linear_combination hh / 2
  simp [hz] at hx

variable {B : Type} [Field B] [NumberField B] [Algebra B K]

def Separated (c : Gal(K/ℚ)) (g : Finset Gal(K/B)) : Prop :=
  ∀ u ∈ g, ∀ v ∈ g, (∀ x, (u*v⁻¹) (c x) = c ((u*v⁻¹) x)) → u=v

theorem signature_bound [IsTotallyComplex K] (hc : IsConj φ c) (hc1 : c ≠ 1)
    (g : Finset Gal(K/B)) (hs : Separated c g) :
    nrRealPlaces (fixedField K c) * g.card ≤ Module.finrank ℚ (fixedField K c) := by
  have hh := MixedTower.Selective.Arithmetic.embeddings_mul_card_le
    (K:=K) (E:=K) (c:=c) (cK:=c) (fun _ => rfl)
    (fun u : ↥g => u.val) Set.univ (fun x _ => ⟨x,rfl⟩) (fun _ _ _ => trivial)
    (fun u v h => Subtype.ext (hs u.val u.property v.val v.property (fun x => h x trivial)))
  rw [← Sqrt241.V2.two_mul_nrRealPlaces_eq_card_isConj hc hc1,absoluteDegree_eq_two_mul _ c hc hc1,
    Nat.card_eq_fintype_card,Fintype.card_coe,Nat.mul_assoc] at hh
  exact Nat.le_of_mul_le_mul_left hh (by decide)

end
end UnitDistance.BinaryTower.ProfileSix
