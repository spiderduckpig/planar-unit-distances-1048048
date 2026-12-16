module

public import UnitDistance.BinaryTower.DirectCharacters
public import UnitDistance.BinaryTower.MarkStageFrob

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

/-! The fixed field of a finite quotient of the maximal pro-two group.
Only five character coordinates, numbered 0 and 5 through 8,
are needed to recover the roots on this field. See also
MixedTower.Base.Conjugation.Signature and MixedTower.Interface.Stage. -/

noncomputable section
open NumberField IsDedekindDomain
open scoped Classical NumberField
namespace UnitDistance.BinaryTower.ProfileDirect.MarkStage
open Direct (B)
open DirectRelations (Support d)
open DirectRelations.Eleven (Γ Omega χ)

open UnitDistance.ArithmeticProP
open DirectRelations.Eleven (root root_sq χ_zero_iff)

variable (U : OpenNormalSubgroup Γ)

abbrev field := IntermediateField.fixedField (U : Subgroup Γ)

theorem finite : FiniteDimensional B (field U) :=
  (openNormalFiniteGaloisField B Omega U).finiteDimensional

theorem galois : IsGalois B (field U) :=
  (openNormalFiniteGaloisField B Omega U).isGalois

attribute [local instance] finite galois

theorem number : NumberField (field U) := NumberField.of_module_finite B _
attribute [local instance] number

theorem fixes (g : Γ) :
    projection U g = 1 ↔ ∀ x : field U, g ((field U).val x) = (field U).val x := by
  have he : (field U).fixingSubgroup = (U : Subgroup Γ) :=
    InfiniteGalois.fixingSubgroup_fixedField (⟨U,U.isClosed⟩ : ClosedSubgroup Γ)
  rw [show projection U g = 1 ↔ g ∈ (U : Subgroup Γ) from QuotientGroup.eq_one_iff g,
    ← he,IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · exact fun h x => h x x.property
  · exact fun h x hx => h ⟨x,hx⟩

def Keeps (k : Fin 11) : Prop := ∀ g ∈ U, (χ g).toAdd k = 0

theorem radical (k : Fin 11) (h : Keeps U k) :
    ∃ y : field U, y^2 = algebraMap B (field U) (d k) := by
  have hm : root k ∈ field U :=
    (IntermediateField.mem_fixedField_iff _ _).mpr (fun g hg => (χ_zero_iff g k).mp (h g hg))
  refine ⟨⟨root k,hm⟩,?_⟩
  exact Subtype.ext (root_sq k)

def slot (i : Fin 4) : Fin 11 := ⟨i.val+5,by omega⟩

theorem slot_value (i : Fin 4) : d (slot i) = (Direct.unitB i).val := by
  fin_cases i <;> rfl

theorem zero_value : d 0 = -1 := by
  change (((Direct.up (Direct.unitA 0)).val : 𝓞 B) : B) = -1
  rw [Direct.unit_zero]
  change ((algebraMap (𝓞 Direct.A) (𝓞 B) (-1) : 𝓞 B) : B) = -1
  rw [map_neg,map_one]
  rfl

theorem imaginary (h : Keeps U 0) : ∃ x : field U, x^2 = -1 := by
  obtain ⟨x,hx⟩ := radical U 0 h
  exact ⟨x,by rw [hx,zero_value,map_neg,map_one]⟩

theorem units (h : ∀ i, Keeps U (slot i)) :
    ∃ w : Fin 4 → field U, ∀ i, w i ^ 2 = algebraMap B (field U) ((Direct.unitB i).val:B) := by
  choose w hw using fun i => radical U (slot i) (h i)
  exact ⟨w,fun i => by rw [hw,slot_value]⟩

theorem finite_quotient : Finite (Γ ⧸ (U : Subgroup Γ)) :=
  Finite.of_equiv Gal(field U/B)
    (openNormalQuotientEquivFiniteGaloisField B Omega U).symm.toEquiv

/-- The one relation needed at a marked prime bounds its entire image. -/
theorem local_bound (v : HeightOneSpectrum (𝓞 B)) (hv : v ∉ Support)
    {D : Type} [Group D] (e : D →* ClassFieldTower.Martinet.Shafarevich.finitePlaceAbsoluteDecompositionGroup B v)
    (hs : (projection U (frob v hv)) ^ 2 = 1) :
    Nat.card ((projection U).comp ((toGlobal v).toMonoidHom.comp e)).range ≤ 2 := by
  let : Finite (Γ ⧸ (U : Subgroup Γ)) := finite_quotient U
  let H := Subgroup.zpowers (projection U (frob v hv))
  have h : ((projection U).comp ((toGlobal v).toMonoidHom.comp e)).range ≤ H := by
    rintro _ ⟨x,rfl⟩
    exact cyclic v hv U (e x)
  refine (Nat.card_le_card_of_injective (Subgroup.inclusion h)
    (Subgroup.inclusion_injective h)).trans ?_
  unfold H
  rw [Nat.card_zpowers]
  exact Nat.le_of_dvd (by decide) (orderOf_dvd_iff_pow_eq_one.mpr hs)

end UnitDistance.BinaryTower.ProfileDirect.MarkStage
