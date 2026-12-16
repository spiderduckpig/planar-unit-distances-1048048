module

public import UnitDistance.BinaryTower.DirectRadicands
public import UnitDistance.BinaryTower.DirectClear
public import UnitDistance.Upstream.Yamaguchi.ClassFieldTheory.KummerTheory.Concrete.SUnitPreparation.SUnitPowerQuotient

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

/-! The two-place S-unit count is 2¹¹. Use the exact radicands for all
classes and then clear even valuations. The finite-set argument is
adapted from MixedTower.Base.Squareclasses. -/

noncomputable section
open WithZero NumberField IsDedekindDomain
open scoped NumberField
open UnitDistance.MixedTower.Relations

namespace UnitDistance.BinaryTower.DirectRelations

open Direct (B)
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

abbrev SU := SUnitGroup (K := B) places
abbrev squares := (powMonoidHom 2 : SU →* SU).range
abbrev SQ := SU ⧸ squares

def asField : SU →* B := Units.coeHom B |>.comp (SU).subtype

def project : SU →* SQ := QuotientGroup.mk' (squares)

theorem project_sq (x : SU) : project x * project x = 1 := by
  rw [← map_mul]
  apply (QuotientGroup.eq_one_iff _).mpr
  exact ⟨x,sq x⟩

theorem square_of_project (x : SU) (hx : project x = 1) :
    IsSquare (asField x) := by
  obtain ⟨y,hy⟩ := (QuotientGroup.eq_one_iff x (N := squares)).mp hx
  change y^2 = x at hy
  exact ⟨asField y,by rw [← hy,sq,map_mul]⟩

theorem two_roots (F : Type) [Field F] [NumberField F] : (primitiveRoots 2 F).Nonempty :=
  ⟨-1,(mem_primitiveRoots (by decide)).mpr (IsPrimitiveRoot.neg_one 0 (by decide))⟩

theorem square_count : Nat.card (SQ) = 2048 := by
  have hmu := two_roots B
  have h := KummerTheory.card_sUnit_nthPowerQuotient (K := B) places 2 hmu
  rw [KummerTheory.totalPlaceCard,places_card,
    InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,Direct.signature_B,
    IsTotallyComplex.nrRealPlaces_eq_zero] at h
  exact h

def sUnit (j : Fin 11) : SU :=
  ⟨Units.mk0 (d j) (radical_ne j), (mem_SUnitGroup_iff _ _).mpr
    (fun v hv => radical_valuation j v (fun h => hv ((places_iff v).mpr h)))⟩

@[simp] theorem sUnit_val (j : Fin 11) :
    asField (sUnit j) = d j := rfl

def productClass (T : Finset (Fin 11)) : SQ := ∏ j ∈ T, project (sUnit j)

theorem productClass_eq (T : Finset (Fin 11)) :
    productClass T = project (∏ j ∈ T, sUnit j) := (map_prod _ _ _).symm

theorem productClass_ne_one {T : Finset (Fin 11)} (hT : T.Nonempty) :
    productClass T ≠ 1 := by
  rw [productClass_eq]
  intro h
  apply independent T hT
  simpa only [map_prod,sUnit_val] using square_of_project _ h

theorem productClass_injective : Function.Injective productClass := by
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
  apply productClass_ne_one hn
  unfold productClass at e ⊢
  have hsd : productClass (T \ U) = productClass (U \ T) :=
    (Finset.prod_sdiff_eq_prod_sdiff_iff (f := fun j => project (sUnit j)) (s := T) (t := U)).mpr e
  rw [Finset.prod_union hd]
  change productClass (T \ U) * productClass (U \ T) = 1
  rw [hsd,productClass_eq,project_sq]

theorem productClass_bijective : Function.Bijective productClass := by
  have : Finite (SQ) := Nat.finite_of_card_ne_zero (by rw [square_count]; decide)
  apply (Nat.bijective_iff_injective_and_card _).mpr
  exact ⟨productClass_injective,by rw [square_count,Nat.card_eq_fintype_card,
    Fintype.card_finset,Fintype.card_fin]; decide⟩

theorem sUnit_squareclasses (x : SU) :
    ∃ T : Finset (Fin 11), IsSquare (asField x * ∏ j ∈ T, d j) := by
  obtain ⟨T,hT⟩ := productClass_bijective.surjective (project x)
  refine ⟨T,?_⟩
  have h : project (x * ∏ j ∈ T, sUnit j) = 1 := by
    rw [map_mul,← productClass_eq,hT,project_sq]
  simpa only [map_mul,map_prod,sUnit_val] using square_of_project _ h

theorem cancel_square {F : Type} [Field F] (x a b y : F) (ha : a ≠ 0)
    (hy : x*a^2*b = y*y) : x*b = y/a*(y/a) := by
  rw [div_mul_div_comm,eq_div_iff (mul_ne_zero ha ha),← hy]
  ring

theorem squareclasses (x : Bˣ) (hx : ∀ v : HeightOneSpectrum (𝓞 B), v ∉ Support →
    IsSquare (v.valuation B (x : B))) :
    ∃ T : Finset (Fin 11), IsSquare ((x : B) * ∏ j ∈ T, d j) := by
  obtain ⟨a,ha⟩ := adjust x hx
  obtain ⟨T,y,hy⟩ := sUnit_squareclasses ⟨x*a^2,ha⟩
  refine ⟨T,y/(a : B),?_⟩
  change ((x*a^2 : Bˣ) : B) * _ = y * y at hy
  rw [Units.val_mul,Units.val_pow_eq_pow_val] at hy
  exact cancel_square _ _ _ _ a.ne_zero hy

end UnitDistance.BinaryTower.DirectRelations
