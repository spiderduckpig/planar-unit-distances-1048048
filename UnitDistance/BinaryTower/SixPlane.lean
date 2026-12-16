module

public import UnitDistance.BinaryTower.SixExponent
public import UnitDistance.BinaryTower.SixSequence

@[expose] public section

/-!
# Explicit conditional bound in real coordinates

The entire hypothesis list is arithmetic. The symmetric square is
counted once per unordered pair in the ordinary Euclidean plane.
-/
namespace UnitDistance.BinaryTower.ProfileSix
open Analytic NumberField NumberField.InfinitePlace
open UnitDistance.NumberFieldAnalysis UnitDistance.RelativeIdealCosets Filter
open scoped Topology Classical
set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2500000
noncomputable section

theorem exponent_from_fields (F K : ℕ → Type)
    [∀ j, Field (F j)] [∀ j, Field (K j)]
    [∀ j, NumberField (F j)] [∀ j, NumberField (K j)]
    [∀ j, Algebra (F j) (K j)]
    [∀ j, Algebra.IsQuadraticExtension (F j) (K j)]
    [∀ j, IsTotallyComplex (K j)]
    (S : ℕ → Type*) [∀ j, Fintype (S j)]
    (ι : ∀ j, K j ≃ₐ[F j] K j) (D : ∀ j, PrimePairFamily (ι j) (S j))
    (v : ∀ j, S j → Place)
    (hdegree : Tendsto (fun j => (Module.finrank ℚ (F j) : ℝ)) atTop atTop)
    (hsig : Tendsto (fun j => UnitDistance.RelativeUnits.signatureRatio (F j)) atTop (𝓝 (1/2)))
    (hunr : ∀ j, FiniteUnramified (F j) (K j))
    (hι : ∀ j, ι j ≠ 1)
    (hb : ∀ j, 0 < nrRealPlaces (F j))
    (hQ : ∀ j s, (Ideal.absNorm ((D j).prime (s, false)).asIdeal : ℝ) = Witness.residueCard (v j s))
    (m : ∀ j, Marks (v j) (Module.finrank ℚ (F j)))
    (hd : ∀ j, Real.log (rootDiscriminant (F j)) ≤ Six.ℓ)
    (hr : ∀ᶠ j in atTop, ResidueBound (F j) (K j) (v j)) :
    (1.04641 : ℝ) ≤
      limsup (fun n : ℕ => Real.log (Exponent.u n : ℝ) / Real.log (n : ℝ)) atTop :=
  Exponent.lower_bound (sequence F K S ι D v hdegree hsig hunr hι hb hQ m hd hr)

end
end UnitDistance.BinaryTower.ProfileSix
