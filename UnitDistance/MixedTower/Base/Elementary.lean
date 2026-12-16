module

public import UnitDistance.MixedTower.Base.Squareclasses
public import UnitDistance.Sqrt241.Relation.SqrtCharacter
public import UnitDistance.Sqrt241.ProP.AbsoluteProPRestriction
public import UnitDistance.Sqrt241.ProP.ProPOpenNormalStage
public import UnitDistance.GeneratedQuadraticSigns

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-!
# The actual elementary extension inside the maximal pro-two field
-/

noncomputable section
open NumberField IsDedekindDomain UnitDistance.MixedTower.Sieve
open UnitDistance.Sqrt241.ProP UnitDistance.Sqrt241.Relation
open UnitDistance.Multiquadratic ClassFieldTower.Sawin
namespace UnitDistance.MixedTower.Base

variable (B : Type) [Field B] [NumberField B]

abbrev Omega : IntermediateField B (AlgebraicClosure B) := maximalProPOutside B 2 (S B)
abbrev Γ := Gal(Omega B/B)
abbrev V := Multiplicative (Fin 11 → ZMod 2)

variable {B}

theorem sqrt_admitted (a : 𝓞 B) (ha : ¬ IsSquare (a : B)) (k : ℕ)
    (hd : a ∣ 30^k) : sqrtRoot (a : B) ∈ Omega B := by
  apply (isAdmissibleFiniteLayer_iff_le_maximalProPOutside B 2 (S B)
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
    apply hw
    change (30 : 𝓞 B) ∈ v.asIdeal
    rcases v.isPrime.mem_or_mem h with h|h
    · rw [show (30 : 𝓞 B) = 2*15 by norm_num]
      exact v.asIdeal.mul_mem_right _ h
    · obtain ⟨y,hy⟩ := hd
      exact v.isPrime.mem_of_pow_mem k (hy.symm ▸ v.asIdeal.mul_mem_right y h)

namespace Data
variable (D : Data B)

def d (k : Fin 11) := rad k D.i D.r D.u D.v

theorem radical_nonsquare (k : Fin 11) : ¬ IsSquare (D.radical k : B) := by
  simpa only [coe_radical,Finset.prod_singleton] using D.independent {k} (Finset.singleton_nonempty k)

theorem root_mem (k : Fin 11) : sqrtRoot (D.d k) ∈ Omega B := by
  simpa only [coe_radical,d] using
    sqrt_admitted (D.radical k) (D.radical_nonsquare k) 36 (D.radical_dvd k)

def root (k : Fin 11) : Omega B := ⟨sqrtRoot (D.d k),D.root_mem k⟩

theorem root_sq (k : Fin 11) : D.root k ^ 2 = algebraMap B (Omega B) (D.d k) := by
  apply (Omega B).val.injective
  rw [map_pow]
  exact sqrtRoot_sq _

theorem root_ne (k : Fin 11) : D.root k ≠ 0 := by
  intro hk
  have h := D.root_sq k
  rw [hk,zero_pow (by decide)] at h
  exact D.radical_ne k ((algebraMap B (Omega B)).injective (h.symm.trans (map_zero _).symm))

def elementary : IntermediateField B (Omega B) := IntermediateField.adjoin B (Set.range D.root)

theorem root_mem_elementary (k : Fin 11) : D.root k ∈ D.elementary :=
  IntermediateField.subset_adjoin _ _ (Set.mem_range_self _)

instance elementary_finite : FiniteDimensional B D.elementary :=
  IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

def rootE (k : Fin 11) : D.elementary := ⟨D.root k,D.root_mem_elementary k⟩

theorem rootE_sq (k : Fin 11) : D.rootE k ^ 2 = algebraMap B D.elementary (D.d k) := by
  apply D.elementary.val.injective
  rw [map_pow]
  exact D.root_sq _

theorem rootE_ne (k : Fin 11) : D.rootE k ≠ 0 :=
  fun h => D.root_ne k (congrArg D.elementary.val h)

theorem fixes_iff (g : Γ B) :
    g ∈ D.elementary.fixingSubgroup ↔ ∀ k, g (D.root k) = D.root k := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h k => h _ (D.root_mem_elementary k),?_⟩
  intro h x hx
  have he : g.toAlgHom.comp D.elementary.val = D.elementary.val := by
    apply IntermediateField.adjoin_algHom_ext
    rintro y ⟨k,rfl⟩
    exact h k
  exact congrArg (fun f : D.elementary →ₐ[B] Omega B => f ⟨x,hx⟩) he

instance elementary_galois : IsGalois B D.elementary := by
  rw [← InfiniteGalois.normal_iff_isGalois]
  constructor
  intro g hg σ
  rw [D.fixes_iff] at hg ⊢
  intro k
  have hsq : (σ⁻¹ (D.root k))^2 = D.root k ^ 2 := by
    rw [← map_pow,D.root_sq,AlgEquiv.commutes]
  change σ (g (σ⁻¹ (D.root k))) = _
  have hh : g (σ⁻¹ (D.root k)) = σ⁻¹ (D.root k) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h|h <;> simp only [h,map_neg,hg]
  rw [hh]
  simp

theorem independent_vector (w : Fin 11 → ZMod 2)
    (h : IsSquare (∏ i, D.d i ^ (w i).val)) : w = 0 := by
  let T := Finset.univ.filter (fun i => w i ≠ 0)
  by_contra hw
  have hT : T.Nonempty := by
    by_contra! he
    apply hw
    funext i
    exact not_ne_iff.mp (fun hn => Finset.notMem_empty i (he ▸
      (show i ∈ T from Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)))
  apply D.independent T hT
  have he : (∏ i, D.d i ^ (w i).val) = ∏ i ∈ T, D.d i := by
    unfold T
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    have hh := (by decide : ∀ a : ZMod 2, a=0 ∨ a=1) (w i)
    rcases hh with e|e <;> simp [e,show (1 : ZMod 2).val = 1 by decide]
  rw [he] at h
  exact h

end Data
end UnitDistance.MixedTower.Base
