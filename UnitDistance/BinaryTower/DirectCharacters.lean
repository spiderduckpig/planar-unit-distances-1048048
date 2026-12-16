module

public import UnitDistance.BinaryTower.DirectElementary

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

/-! Evaluate a Galois action on the eleven square roots. These signs
are independent and suffice for all elements having even valuations
outside the dyads. Follows MixedTower.Base.Character and Roots. -/

noncomputable section
open WithZero NumberField IsDedekindDomain
open scoped NumberField
open UnitDistance.MixedTower.Relations

namespace UnitDistance.BinaryTower.DirectRelations

open UnitDistance.Sqrt241.ProP UnitDistance.Sqrt241.Relation
open UnitDistance.Multiquadratic ClassFieldTower.Sawin
open Direct (B)
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
namespace Eleven

def χ : Γ →ₜ* V where
  toMonoidHom := (rootSignHom d rootE rootE_sq rootE_ne).comp
    (AlgEquiv.restrictNormalHom elementary)
  continuous_toFun := (continuous_of_discreteTopology (f :=
    rootSignHom d rootE rootE_sq rootE_ne)).comp
      (InfiniteGalois.restrictNormalHom_continuous elementary)

theorem χ_surjective : Function.Surjective χ :=
  (rootSignHom_surjective d rootE rootE_sq rootE_ne independent_vector).comp
    (AlgEquiv.restrictNormalHom_surjective (Omega))

theorem χ_action (g : Γ) (k : Fin 11) :
    g (root k) = binarySign ((χ g).toAdd k) * root k := by
  have h := rootCharacter_action d rootE rootE_sq
    (AlgEquiv.restrictNormalHom elementary g) k
  have e := congrArg elementary.val h
  rw [map_mul,binarySign,map_intCast,← binarySign] at e
  exact (AlgEquiv.restrictNormalHom_apply elementary g (rootE k)).symm.trans e

theorem χ_zero_iff (g : Γ) (k : Fin 11) :
    (χ g).toAdd k = 0 ↔ g (root k) = root k := by
  rw [χ_action]
  have h0 : (binarySign 0 : Omega) = 1 := by simp [binarySign,binarySignInteger]
  constructor
  · intro h
    rw [h,h0,one_mul]
  · intro h
    apply binarySign_injective (E := Omega)
    apply mul_right_cancel₀ (root_ne k)
    rw [h,h0,one_mul]

theorem χ_absolute_zero_iff (σ : Gal(AlgebraicClosure B/B)) (k : Fin 11)
    (x : AlgebraicClosure B) (hx : x^2 = algebraMap B _ (d k)) :
    (χ (absoluteToMaximalProPOutside B 2 Support σ)).toAdd k = 0 ↔ σ x = x := by
  rw [χ_zero_iff,← (Omega).val.injective.eq_iff]
  have he : ∀ y : Omega, (Omega).val.toRingHom (absoluteToMaximalProPOutside B 2 Support σ y) = σ y :=
    absoluteToMaximalProPOutside_apply B 2 Support σ
  rw [he]
  change σ (root k : AlgebraicClosure B) = (root k : AlgebraicClosure B) ↔ _
  have hs : x^2 = (root k : AlgebraicClosure B)^2 :=
    hx.trans (UnitDistance.Sqrt241.Relation.sqrtRoot_sq _).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
  · rw [h]
  · rw [h,map_neg,neg_inj]

theorem χ_fixing : χ.toMonoidHom.ker = elementary.fixingSubgroup := by
  ext g
  rw [MonoidHom.mem_ker,fixes_iff]
  change χ g = 1 ↔ _
  rw [← Multiplicative.toAdd.injective.eq_iff,funext_iff]
  exact forall_congr' (χ_zero_iff g)

theorem elementary_degree : Module.finrank B elementary = 2048 := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index,← χ_fixing,
    Subgroup.index_ker,MonoidHom.range_eq_top.mpr χ_surjective,
    Nat.card_congr Subgroup.topEquiv.toEquiv,Nat.card_congr Multiplicative.toAdd]
  simp [Nat.card_eq_fintype_card,ZMod.card]

variable {K : Type*} [Field K] [Algebra B K]

theorem isSquare_of_valuation
    (hK : ∀ k, IsSquare (algebraMap B K (d k)))
    (a : B) (ha : ∀ v : HeightOneSpectrum (𝓞 B), v ∉ Support → IsSquare (v.valuation B a)) :
    IsSquare (algebraMap B K a) := by
  by_cases h0 : a = 0
  · simp [h0]
  obtain ⟨T,b,hb⟩ := squareclasses (Units.mk0 a h0) ha
  change a * ∏ j ∈ T, d j = b * b at hb
  choose x hx using hK
  let y := ∏ j ∈ T, x j
  have hy : algebraMap B K (∏ j ∈ T, d j) = y * y := by
    simp only [map_prod,hx,Finset.prod_mul_distrib,y]
  have hne : y * y ≠ 0 := by
    rw [← hy,map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => (map_ne_zero _).mpr (radical_ne j)
  refine ⟨algebraMap B K b / y,?_⟩
  rw [div_mul_div_comm,eq_div_iff hne,← hy,← map_mul,← map_mul,hb]

theorem elementary_isSquare (k : Fin 11) :
    IsSquare (algebraMap B elementary (d k)) :=
  ⟨rootE k, by rw [← sq,rootE_sq]⟩

theorem elementary_isSquare_of_valuation
    (a : B) (ha : ∀ v : HeightOneSpectrum (𝓞 B), v ∉ Support → IsSquare (v.valuation B a)) :
    IsSquare (algebraMap B elementary a) :=
  isSquare_of_valuation elementary_isSquare a ha

end Eleven

end UnitDistance.BinaryTower.DirectRelations
