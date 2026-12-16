module

public import UnitDistance.BinaryTower.DirectReal
public import UnitDistance.BinaryTower.DirectDifferent
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

@[expose] public section

/-! There is exactly one real place of the degree-nine field and it becomes complex in the extension. -/
namespace UnitDistance.BinaryTower.Direct
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open NumberField Polynomial
noncomputable section

open InfinitePlace

theorem theta_root (f : A →+* ℝ) : H (f theta) = 0 := by
  rw [← map_H,eq_theta,map_zero]

theorem unique_real (f g : A →+* ℝ) : f = g := by
  have h : f.toRatAlgHom = g.toRatAlgHom :=
    AdjoinRoot.algHom_ext (unique (theta_root f) (theta_root g))
  exact congrArg AlgHom.toRingHom h

theorem signature_A : nrRealPlaces A = 1 ∧ nrComplexPlaces A = 4 := by
  classical
  have h₁ : nrRealPlaces A ≤ 1 := by
    apply Fintype.card_le_one_iff_subsingleton.mpr
    constructor
    rintro ⟨v,hv⟩ ⟨w,hw⟩
    apply Subtype.ext
    change v = w
    apply embedding_injective A
    apply RingHom.ext
    intro x
    rw [← embedding_of_isReal_apply hv,← embedding_of_isReal_apply hw,
      unique_real (embedding_of_isReal hv) (embedding_of_isReal hw)]
  have h₂ := card_add_two_mul_card_eq_rank A
  rw [degree_A] at h₂
  omega

theorem real_delta (f : A →+* ℝ) : f (delta.ev theta) < 0 := by
  rw [V.map_ev]
  exact delta_neg (theta_root f)

instance complex_B : IsTotallyComplex B := by
  refine ⟨fun w => not_isReal_iff_isComplex.mp ?_⟩
  intro hw
  let f := embedding_of_isReal hw
  have h := congrArg f sqrt_delta
  rw [map_pow] at h
  exact (real_delta (f.comp (algebraMap A B))).not_ge
    (h ▸ sq_nonneg (f (2*eta-1)))

theorem signature_B : nrComplexPlaces B = 9 := by
  have h := card_add_two_mul_card_eq_rank B
  rw [IsTotallyComplex.nrRealPlaces_eq_zero,degree_B] at h
  omega

end

end UnitDistance.BinaryTower.Direct
