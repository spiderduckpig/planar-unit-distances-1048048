module

public import UnitDistance.MixedTower.Base.Valuations
public import UnitDistance.MixedTower.Base.Radicals
public import UnitDistance.Upstream.Yamaguchi.ClassFieldTheory.KummerTheory.Concrete.SUnitPreparation.SUnitPowerQuotient

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-!
# Complete classification of the allowable square classes

The S-unit theorem in Yamaguchi's `SUnitPowerQuotient` gives exactly
2^11 classes. Independence of the eleven explicit radicands implies
that all these classes occur. The S-class group calculation gives the
extension to all elements of even order away from S.
-/

noncomputable section
open NumberField IsDedekindDomain UnitDistance.MixedTower.Sieve
namespace UnitDistance.MixedTower.Base

variable (B : Type) [Field B] [NumberField B]

abbrev SU := SUnitGroup (K := B) (SFin B)
abbrev squares := (powMonoidHom 2 : SU B →* SU B).range
abbrev SQ := SU B ⧸ squares B

def asField : SU B →* B := Units.coeHom B |>.comp (SU B).subtype

def project : SU B →* SQ B := QuotientGroup.mk' (squares B)

theorem project_sq (x : SU B) : project B x * project B x = 1 := by
  rw [← map_mul]
  apply (QuotientGroup.eq_one_iff _).mpr
  exact ⟨x,sq x⟩

theorem square_of_project (x : SU B) (hx : project B x = 1) :
    IsSquare (asField B x) := by
  obtain ⟨y,hy⟩ := (QuotientGroup.eq_one_iff x (N := squares B)).mp hx
  change y^2 = x at hy
  exact ⟨asField B y,by rw [← hy,sq,map_mul]⟩

namespace Data
variable {B} (D : Data B)
include D

theorem square_count : Nat.card (SQ B) = 2048 := by
  have hmu : (primitiveRoots 2 B).Nonempty :=
    ⟨-1,(mem_primitiveRoots (by decide)).mpr (IsPrimitiveRoot.neg_one 0 (by decide))⟩
  have h := KummerTheory.card_sUnit_nthPowerQuotient (K := B) (SFin B) 2 hmu
  have := D.totallyComplex
  rw [KummerTheory.totalPlaceCard,D.SFin_card,
    InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,D.complexPlaces,
    IsTotallyComplex.nrRealPlaces_eq_zero] at h
  exact h

def sUnit (j : Fin 11) : SU B :=
  ⟨Units.mk0 _ (D.radical_ne j),by
    rw [SU,mem_SUnitGroup_iff]
    intro v hv
    exact D.radical_valuation j v (fun h => hv ((S_finite B).mem_toFinset.mpr h))⟩

@[simp] theorem sUnit_val (j : Fin 11) :
    asField B (D.sUnit j) = rad j D.i D.r D.u D.v := rfl

def productClass (T : Finset (Fin 11)) : SQ B := ∏ j ∈ T, project B (D.sUnit j)

theorem productClass_eq (T : Finset (Fin 11)) :
    D.productClass T = project B (∏ j ∈ T, D.sUnit j) := (map_prod _ _ _).symm

theorem productClass_ne_one {T : Finset (Fin 11)} (hT : T.Nonempty) :
    D.productClass T ≠ 1 := by
  rw [D.productClass_eq]
  intro h
  apply D.independent T hT
  simpa only [map_prod,sUnit_val] using square_of_project B _ h

theorem productClass_injective : Function.Injective D.productClass := by
  intro T U e
  by_contra he
  have hn : ((T \ U) ∪ (U \ T)).Nonempty := by
    by_contra! h
    apply he
    ext j
    have := Finset.notMem_empty j
    rw [← h,Finset.mem_union,Finset.mem_sdiff,Finset.mem_sdiff] at this
    tauto
  have hd : Disjoint (T \ U) (U \ T) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  apply D.productClass_ne_one hn
  unfold productClass at e ⊢
  have hsd : D.productClass (T \ U) = D.productClass (U \ T) :=
    (Finset.prod_sdiff_eq_prod_sdiff_iff (f := fun j => project B (D.sUnit j)) (s := T) (t := U)).mpr e
  rw [Finset.prod_union hd]
  change D.productClass (T \ U) * D.productClass (U \ T) = 1
  rw [hsd,D.productClass_eq,project_sq]

theorem productClass_bijective : Function.Bijective D.productClass := by
  have : Finite (SQ B) := Nat.finite_of_card_ne_zero (by rw [D.square_count]; decide)
  apply (Nat.bijective_iff_injective_and_card _).mpr
  exact ⟨D.productClass_injective,by rw [D.square_count,Nat.card_eq_fintype_card,
    Fintype.card_finset,Fintype.card_fin]; decide⟩

theorem sUnit_squareclasses (x : SU B) :
    ∃ T : Finset (Fin 11), IsSquare (asField B x * ∏ j ∈ T, rad j D.i D.r D.u D.v) := by
  obtain ⟨T,hT⟩ := D.productClass_bijective.surjective (project B x)
  refine ⟨T,?_⟩
  have h : project B (x * ∏ j ∈ T, D.sUnit j) = 1 := by
    rw [map_mul,← D.productClass_eq,hT,project_sq]
  simpa only [map_mul,map_prod,sUnit_val] using square_of_project B _ h

theorem squareclasses (x : Bˣ) (hx : ∀ v : HeightOneSpectrum (𝓞 B), v ∉ S B →
    IsSquare (v.valuation B (x : B))) :
    ∃ T : Finset (Fin 11), IsSquare ((x : B) * ∏ j ∈ T, rad j D.i D.r D.u D.v) := by
  obtain ⟨a,ha⟩ := D.adjust x hx
  obtain ⟨T,y,hy⟩ := D.sUnit_squareclasses ⟨x*a^2,ha⟩
  refine ⟨T,y/(a : B),?_⟩
  change ((x*a^2 : Bˣ) : B) * _ = y * y at hy
  rw [Units.val_mul,Units.val_pow_eq_pow_val] at hy
  rw [div_mul_div_comm,eq_div_iff (mul_ne_zero a.ne_zero a.ne_zero),← hy]
  ring

end Data
end UnitDistance.MixedTower.Base
