module

public import UnitDistance.BinaryTower.StripStableTransport
public import UnitDistance.BinaryTower.CoinFiveCoverCut
public import UnitDistance.BinaryTower.DirectPlaces

/-! The two places above the rational mark are exchanged by the involution.
Their procyclic decomposition images need no compatible choices of generators. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 480000

noncomputable section
open NumberField IsDedekindDomain
open scoped Classical NumberField
namespace UnitDistance.BinaryTower.ProfileDirect.MarkStage
open Direct (A B)
open DirectRelations (Support)
open DirectRelations.Eleven (Γ Omega)

open ClassFieldTower.Martinet.Shafarevich
open ClassFieldTower.Cohomology.ProfiniteInteger
open CoinFive.Cover (project ker_le project_sq project_local)

namespace Transport

theorem mark_left : mate (marks 0) = marks 1 := by
  apply HeightOneSpectrum.ext
  rw [mate,finitePlaceEquiv_asIdeal]
  exact Direct.exchanged

theorem mate_mate (v : Prime) : mate (mate v) = v := by
  unfold mate
  rw [← finitePlaceEquiv_mul,Direct.j_mul_j,finitePlaceEquiv_one]

theorem mate_mark (i : Fin 2) : ∃ j, mate (marks i) = marks j := by
  fin_cases i
  · exact ⟨1,mark_left⟩
  · refine ⟨0,?_⟩
    change mate (marks 1) = marks 0
    rw [← mark_left,mate_mate]

theorem frob_local (v : Prime) (h : v ∉ Support) :
    ∃ g : Abs v, localMap v g = frob v h := by
  obtain ⟨u,hu⟩ := QuotientGroup.mk'_surjective (finitePlaceAbsoluteInertiaSubgroup B v)
    ((unramifiedEquiv v).symm generator)
  obtain ⟨g,rfl⟩ := (decomp v).surjective u
  exact ⟨g,congrArg (factor v h) hu⟩

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  (t : Γ →ₜ* E)

theorem local_square (v : Prime) (h : v ∉ Support) (hs : t (frob v h) ^ 2 = 1)
    (g : Abs v) : t (localMap v g) ^ 2 = 1 := by
  have hp : ∀ z, t (fromZ v h z) ^ 2 = 1 := by
    intro z
    refine denseRange_integersMap.induction_on z ?_ ?_
    · exact isClosed_eq ((t.continuous.comp (fromZ v h).continuous).pow 2) continuous_const
    · intro n
      change t (fromZ v h (integersMap (Multiplicative.ofAdd n.toAdd))) ^ 2 = 1
      rw [integersMap_apply,map_zpow,map_zpow,← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast]
      change (t (frob v h)^2)^_ = 1
      rw [hs,one_zpow]
  have hx := hp (unramifiedEquiv v (QuotientGroup.mk' _ (decomp v g)))
  change t (factor v h ((unramifiedEquiv v).symm
    (unramifiedEquiv v (QuotientGroup.mk' _ (decomp v g))))) ^ 2 = 1 at hx
  rw [ContinuousMulEquiv.symm_apply_apply] at hx
  exact hx

theorem square_marks (C : Lift) (h : ∀ i, marks i ∉ Support)
    (hs : ∀ i, t (frob (marks i) (h i)) ^ 2 = 1) (i : Fin 2) :
    t (C.action (frob (marks i) (h i))) ^ 2 = 1 := by
  obtain ⟨g,hg⟩ := frob_local (marks i) (h i)
  obtain ⟨j,hj⟩ := mate_mark i
  rw [← hg]
  obtain ⟨u,hu⟩ := isConj_iff.mp ((conjugate _ _ hj C g).pow 2)
  rw [← map_pow,← hu,map_mul,map_mul,map_inv,map_pow,local_square t _ (h j) (hs j),
    mul_one,mul_inv_cancel]

end Transport

theorem Lift.project_stable (C : Lift) (ℓ : Fin 2 → Set Γ) (h : ∀ i, marks i ∉ Support)
    (hl : ∀ j, ∀ x ∈ ℓ j, ∃ z ∈ ℓ j, IsConj z (C.action x)) :
    ∀ x, project ℓ (fun i => frob (marks i) (h i)) x = 1 →
      project ℓ (fun i => frob (marks i) (h i)) (C.action x) = 1 := by
  let y := fun i => frob (marks i) (h i)
  let σ : Γ →ₜ* Γ := ⟨C.action.toMulEquiv.toMonoidHom,C.action.continuous⟩
  have hk : CoinFive.Cover.kernel ℓ y ≤ ((project ℓ y).comp σ).toMonoidHom.ker := by
    apply ker_le
    · intro j x hx
      obtain ⟨z,hz,he⟩ := hl j x hx
      change project ℓ y (C.action x) = 1
      rw [← (isConj_iff.mp he).choose_spec,map_mul,map_mul,map_inv,project_local ℓ y j hz,
        mul_one,mul_inv_cancel]
    · exact Transport.square_marks (project ℓ y) C h (project_sq ℓ y)
  exact fun x hx => hk ((QuotientGroup.eq_one_iff _).mp hx)

end UnitDistance.BinaryTower.ProfileDirect.MarkStage
