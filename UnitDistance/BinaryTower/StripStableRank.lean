module

public import UnitDistance.BinaryTower.StripStableDyads
public import UnitDistance.MixedTower.Local.Conjugation

/-! The local involution fixes the smaller completion pointwise, and
witnesses the lower bound on its relative degree. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 480000

noncomputable section
open NumberField IsDedekindDomain
open scoped Classical NumberField
namespace UnitDistance.BinaryTower.DirectRelations
open Direct (A B)


open ProfileDirect.MarkStage.Transport
variable (j : Fin 2)

abbrev involution := localJ _ _ (dyad_fixed j)

theorem involution_base (x : B) : involution j (algebraMap B _ x) = algebraMap B _ (Direct.j x) :=
  localJ_base _ _ (dyad_fixed j) x

theorem involution_fixed (x : SmallAdic j) :
    involution j (algebraMap (SmallAdic j) (Adic j) x) = algebraMap (SmallAdic j) _ x := by
  have h : Continuous (algebraMap (SmallAdic j) (Adic j)) := continuous_algebraMap _ _
  have ht : Continuous (involution j) := localJ_continuous _ _ _
  refine ((lowerDyad j).denseRange_algebraMap A).induction_on x (isClosed_eq (ht.comp h) h) ?_
  intro y
  change involution j (algebraMap (SmallAdic j) (Adic j) (algebraMap A _ y)) = _
  rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A B (Adic j)]
  rw [involution_base,Direct.j.commutes]

private theorem inj {F E : Type} [Field F] [Field E] [Algebra F E] :
    Function.Injective (algebraMap F E) := (algebraMap F E).injective

theorem small_degree : Module.finrank (SmallAdic j) (Adic j) = 2 := by
  have hh : Module.finrank (SmallAdic j) (Adic j) ≤ 2 :=
    (Under.rank_le (lowerDyad j) (dyads j)).trans_eq Direct.degree_relB
  have ht : Module.finrank (SmallAdic j) (Adic j) ≠ 1 := by
    intro he
    have hs := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp he).2
    obtain ⟨y,hy⟩ := hs (algebraMap B (Adic j) Direct.eta)
    have h := involution_fixed j y
    rw [hy,involution_base] at h
    exact Direct.j_eta_ne (inj (F:=B) (E:=Adic j) h)
  have := Module.finrank_pos (R:=SmallAdic j) (M:=Adic j)
  omega

scoped instance smallCharZero : CharZero (SmallAdic j) :=
  ProfileDirect.MarkStage.local_char _

scoped instance smallQuad : Algebra.IsQuadraticExtension (SmallAdic j) (Adic j) :=
  ⟨small_degree j⟩

theorem smallGalois : IsGalois (SmallAdic j) (Adic j) := inferInstance

abbrev LocalClosure := AlgebraicClosure (Adic j)

end UnitDistance.BinaryTower.DirectRelations
