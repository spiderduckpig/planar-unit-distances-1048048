module

public import UnitDistance.MixedTower.Arithmetic.Signature
public import UnitDistance.Sqrt241.Geometry.GaloisFixedField
public import UnitDistance.Sqrt241.Geometry.ImaginaryQuadraticContinuation
public import UnitDistance.RelativeHeckeRightHalfPlane
public import UnitDistance.HeckeQuadraticContinuation

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

/-!
# Imaginary quadratic subextensions in fields stable under conjugation

These versions of the Sqrt241 fixed-field arguments require only the
chosen complex conjugation. The fields need not be normal over ℚ.
-/

noncomputable section
open NumberField NumberField.ComplexEmbedding NumberField.InfinitePlace
namespace UnitDistance.MixedTower
open GaloisConjugation NumberFieldAnalysis

variable {K : Type} [Field K] [NumberField K]
  (φ : K →+* ℂ) (c : Gal(K/ℚ)) (hc : IsConj φ c) (hc1 : c ≠ 1)

theorem no_real (x : K) (hx : x^2 = -1) (ψ : K →+* ℂ) : ¬ IsReal ψ := by
  intro h
  have hs := congrArg h.embedding hx
  simp only [map_pow,map_neg,map_one] at hs
  nlinarith [sq_nonneg (h.embedding x)]

theorem complex (x : K) (hx : x^2 = -1) : IsTotallyComplex K := by
  refine ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.mp ?_⟩
  intro hw
  exact no_real x hx w.embedding (InfinitePlace.isReal_iff.mp hw)

include hc1 in
theorem fixed_ne_one : Sqrt241.GaloisConjugation.fixedAutomorphism c ≠ 1 := by
  intro he
  apply hc1
  ext x
  exact congrArg (fun e : K ≃ₐ[fixedField K c] K => e x) he

include hc hc1 in
theorem unramified (r i : K) (hr : r^2 = 3) (hi : i^2 = -1) :
    FiniteUnramified (fixedField K c) K := by
  have h3 : r^2 = ((3:ℕ):K) := by simpa using hr
  exact Sqrt241.ImaginaryRoot.finiteUnramified_of_real_place (fixedField K c) K
    (Sqrt241.QuadraticRoot.fixedRoot φ c hc r h3)
    (Sqrt241.QuadraticRoot.fixedRoot_sq φ c hc r h3)
    i hi (relativeDegree_eq_two φ c hc hc1) (nrRealPlaces_pos φ c hc)

include hc hc1 in
theorem entire (r i : K) (hr : r^2 = 3) (hi : i^2 = -1) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ z : ℂ, 1 < z.re →
      completedZetaRight K z = completedZetaRight (fixedField K c) z * L z := by
  let := complex i hi
  have h3 : r^2 = ((3:ℕ):K) := by simpa using hr
  obtain ⟨L,hL,hfactor⟩ :=
    Sqrt241.NumberFieldAnalysis.exists_entire_relative_factor_of_imaginary_quadratic
      (fixedField K c) K
      (Sqrt241.QuadraticRoot.fixedRoot φ c hc r h3)
      (Sqrt241.QuadraticRoot.fixedRoot_sq φ c hc r h3)
      (nrRealPlaces_pos φ c hc) i hi (relativeDegree_eq_two φ c hc hc1)
      (unramified φ c hc hc1 r i hr hi)
  exact ⟨L,hL,fun z hz => rightHalfPlaneFactor_of_entireFactor (fixedField K c) K hfactor hz⟩

end UnitDistance.MixedTower
