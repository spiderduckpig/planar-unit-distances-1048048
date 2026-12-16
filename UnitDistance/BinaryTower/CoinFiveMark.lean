module

public import UnitDistance.BinaryTower.MarkStageCriterion

@[expose] public section

/-! The minus-one character detects each marked Frobenius.
Otherwise its quadratic field would have local degree at most one,
contradicting the residue-field calculation at norm 27. -/
namespace UnitDistance.BinaryTower.ProfileDirect.MarkStage
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
set_option backward.privateInPublic true
noncomputable section


open NumberField IsDedekindDomain UnitDistance.NumberFieldAnalysis
open scoped NumberField
open Direct (B)
open DirectRelations (Support)
open DirectRelations.Eleven (Γ Omega χ)
open UnitDistance.MixedTower UnitDistance.MixedTower.Layers
open ClassFieldTower.Martinet.Shafarevich

attribute [local instance] finite galois number Adjoined.valuation Adjoined.nonarch
  Adjoined.fin Adjoined.gal

theorem ef_one (U : OpenNormalSubgroup Γ) (v : HeightOneSpectrum (𝓞 B)) (hv : v ∉ Support)
    (hs : projection U (frob v hv) = 1) (P : PrimeFiber B (field U) v) :
    P.1.asIdeal.ramificationIdx (𝓞 B) * P.1.asIdeal.inertiaDeg (𝓞 B) ≤ 1 := by
  let : IsGalois (v.adicCompletion B) (localField v (field U).val) :=
    Adjoined.galois v (realize U)
  let w : Above (field U) v := chosenFinitePlaceExtension v
  have he := (Adjoined.orders v (realize U) w).1.symm.trans (Localization.ef v w P)
  let : Finite (Γ ⧸ (U : Subgroup Γ)) := finite_quotient U
  have hk := kernel v (field U).val (projection U) (fixes U)
  apply he.symm.le.trans
  apply (card_le_of_kernel _ hk.le).trans
  have heq : ((projection U).comp (localMap v)).range = ⊥ := by
    apply bot_unique
    rintro _ ⟨g,rfl⟩
    have h := cyclic v hv U (decomp v g)
    rw [hs,Subgroup.zpowers_one_eq_bot] at h
    exact h
  rw [heq,Subgroup.card_bot]

private theorem rank_pos {F K : Type} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] : 0 < Module.finrank F K := Module.finrank_pos

theorem marked_sign (i : Fin 2) : (χ (markedFrob i)).toAdd 0 = 1 := by
  by_contra h
  have hz : (χ (markedFrob i)).toAdd 0 = 0 :=
    ((by decide : ∀ z : ZMod 2, z = 1 ∨ z = 0) _).resolve_left h
  let U : OpenNormalSubgroup Γ :=
    { toSubgroup := (unitSign 0).ker
      isOpen' := (isOpen_discrete {z : DirectRelations.Eleven.V | z.toAdd 0 = 0}).preimage
        χ.continuous
      isNormal' := inferInstance }
  let := finite U
  let := galois U
  let := number U
  obtain ⟨x,hx⟩ := imaginary U (fun _ h => h)
  have hs : projection U (markedFrob i) = 1 := (QuotientGroup.eq_one_iff _).mpr hz
  have hd := doubled U hx i (by rw [hs,one_pow])
  have hh := primeFiber_card_mul_of_uniform B (field U) (marks i) 1 2 hd
  have : 0 < Module.finrank B (field U) := rank_pos
  obtain ⟨P⟩ := Fintype.card_pos_iff.mp
    (show 0 < Fintype.card (PrimeFiber B (field U) (marks i)) by omega)
  have hu := ef_one U (marks i) (off i) hs P
  rw [(hd P).1,(hd P).2] at hu
  exact absurd hu (by decide)

end
end UnitDistance.BinaryTower.ProfileDirect.MarkStage
