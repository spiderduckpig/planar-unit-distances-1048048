module

public import UnitDistance.BinaryTower.DirectUnitRange
public import UnitDistance.Sqrt241.Relation.SqrtCharacter
public import UnitDistance.Sqrt241.ProP.AbsoluteProPRestriction
public import UnitDistance.Sqrt241.ProP.ProPOpenNormalStage
public import UnitDistance.GeneratedQuadraticSigns

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

/-! Adjoin the eleven square roots inside the maximal pro-2 extension
unramified outside the two dyads. Adapted from MixedTower.Base.Elementary. -/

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

abbrev Omega : IntermediateField B (AlgebraicClosure B) := maximalProPOutside B 2 Support
abbrev Γ := Gal(Omega/B)
abbrev V := Multiplicative (Fin 11 → ZMod 2)

theorem sqrt_admitted (a : 𝓞 B) (ha : ¬ IsSquare (a : B))
    (hd : a ∣ (2 : 𝓞 B)) : sqrtRoot (a : B) ∈ Omega := by
  apply (isAdmissibleFiniteLayer_iff_le_maximalProPOutside B 2 Support
      (sqrtField (a : B) ha)).mp _ (sqrtRoot_mem _ ha)
  constructor
  · apply IsPGroup.of_card (n := 1)
    rw [IsGalois.card_aut_eq_finrank]
    exact sqrtField_finrank _ ha
  · intro w hw
    apply sqrtField_unramified a ha w
    intro h
    let v := finitePlaceBelow (K := B) w
    change 2*a ∈ v.asIdeal at h
    apply outside_dyads (v:=v) hw
    rcases v.isPrime.mem_or_mem h with h|h
    · exact h
    obtain ⟨y,hy⟩ := hd
    exact hy.symm ▸ v.asIdeal.mul_mem_right y h

theorem radical_nonsquare (k : Fin 11) : ¬ IsSquare (radical k : B) := by
  simpa only [Finset.prod_singleton,d] using independent {k} (Finset.singleton_nonempty k)

theorem root_mem (k : Fin 11) : sqrtRoot (d k) ∈ Omega :=
  sqrt_admitted (radical k) (radical_nonsquare k) (radical_dvd k)

def root (k : Fin 11) : Omega := ⟨sqrtRoot (d k),root_mem k⟩

theorem root_sq (k : Fin 11) : root k ^ 2 = algebraMap B (Omega) (d k) := by
  apply (Omega).val.injective
  rw [map_pow]
  exact sqrtRoot_sq _

theorem field_injective (E L : Type) [Field E] [Field L] [Algebra E L] :
    Function.Injective (algebraMap E L) := (algebraMap E L).injective

theorem root_ne (k : Fin 11) : root k ≠ 0 := by
  intro hk
  have h := root_sq k
  rw [hk,zero_pow (by decide)] at h
  exact radical_ne k (field_injective B Omega (h.symm.trans (map_zero _).symm))

def elementary : IntermediateField B (Omega) := IntermediateField.adjoin B (Set.range root)

theorem root_mem_elementary (k : Fin 11) : root k ∈ elementary :=
  IntermediateField.subset_adjoin _ _ (Set.mem_range_self _)

instance elementary_finite : FiniteDimensional B elementary :=
  IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

def rootE (k : Fin 11) : elementary := ⟨root k,root_mem_elementary k⟩

theorem rootE_sq (k : Fin 11) : rootE k ^ 2 = algebraMap B elementary (d k) := by
  apply elementary.val.injective
  rw [map_pow]
  exact root_sq _

theorem rootE_ne (k : Fin 11) : rootE k ≠ 0 :=
  fun h => root_ne k (congrArg elementary.val h)

theorem fixes_iff (g : Γ) :
    g ∈ elementary.fixingSubgroup ↔ ∀ k, g (root k) = root k := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h k => h _ (root_mem_elementary k),?_⟩
  intro h x hx
  have he : g.toAlgHom.comp elementary.val = elementary.val := by
    apply IntermediateField.adjoin_algHom_ext
    rintro y ⟨k,rfl⟩
    exact h k
  exact congrArg (fun f : elementary →ₐ[B] Omega => f ⟨x,hx⟩) he

instance elementary_galois : IsGalois B elementary := by
  rw [← InfiniteGalois.normal_iff_isGalois]
  constructor
  intro g hg σ
  rw [fixes_iff] at hg ⊢
  intro k
  have hsq : (σ⁻¹ (root k))^2 = root k ^ 2 := by
    rw [← map_pow,root_sq,AlgEquiv.commutes]
  change σ (g (σ⁻¹ (root k))) = _
  have hh : g (σ⁻¹ (root k)) = σ⁻¹ (root k) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h|h <;> simp only [h,map_neg,hg]
  rw [hh]
  simp

theorem independent_vector (w : Fin 11 → ZMod 2)
    (h : IsSquare (∏ i, d i ^ (w i).val)) : w = 0 := by
  let T := Finset.univ.filter (fun i => w i ≠ 0)
  by_contra hw
  have hT : T.Nonempty := by
    by_contra! he
    apply hw
    funext i
    exact not_ne_iff.mp (fun hn => Finset.notMem_empty i (he ▸
      (show i ∈ T from Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)))
  apply independent T hT
  have he : (∏ i, d i ^ (w i).val) = ∏ i ∈ T, d i := by
    unfold T
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    have hh := (by decide : ∀ a : ZMod 2, a=0 ∨ a=1) (w i)
    rcases hh with e|e <;> simp [e,show (1 : ZMod 2).val = 1 by decide]
  rw [he] at h
  exact h

end Eleven

end UnitDistance.BinaryTower.DirectRelations
