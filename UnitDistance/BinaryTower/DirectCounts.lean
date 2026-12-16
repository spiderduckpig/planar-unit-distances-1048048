module

public import UnitDistance.BinaryTower.DirectCensus

@[expose] public section

/-! Reduce the planar exponent to a sequence of fields with the norm-729 counts. -/
namespace UnitDistance.BinaryTower.ProfileDirect
open Analytic NumberField NumberField.InfinitePlace
open UnitDistance.NumberFieldAnalysis UnitDistance.RelativeIdealCosets Filter
open Octic.Critical
open scoped Topology Classical
set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2500000
noncomputable section

theorem sequence_from_census (F K : ℕ → Type)
    [∀ j, Field (F j)] [∀ j, Field (K j)]
    [∀ j, NumberField (F j)] [∀ j, NumberField (K j)]
    [∀ j, Algebra (F j) (K j)]
    [∀ j, Algebra.IsQuadraticExtension (F j) (K j)]
    [∀ j, IsTotallyComplex (K j)]
    (ι : ∀ j, K j ≃ₐ[F j] K j)
    (hdegree : Tendsto (fun j => Module.finrank ℚ (F j)) atTop atTop)
    (hsig : Tendsto (fun j => (nrRealPlaces (F j):ℝ)/(Module.finrank ℚ (F j):ℝ)) atTop (𝓝 0))
    (hunr : ∀ j, FiniteUnramified (F j) (K j))
    (hι : ∀ j, ι j ≠ 1)
    (hb : ∀ j, 0 < nrRealPlaces (F j))
    (hd : ∀ j, Real.log (rootDiscriminant (F j)) ≤ D18.ℓ)
    (hc : ∀ j, Census (ι j) (hι j))
    (hz : ∀ L : Type, ∀ [Field L] [NumberField L], OnLine L) :
    Target := by
  choose v hv hm using fun j => marked_list (ι j) (hι j) (hc j)
  exact sequence_from_tower F K (fun j => ListIndex (ι j) (hι j)) ι
    (fun j => listFamily (ι j) (hι j)) v hdegree (ProfileSix.signature_limit F hsig) hunr hι hb hv
    (fun j => (hm j).some) hd (fun j => list_covers (ι j) (hι j) (hc j).lower)
    (fun j => hz _) (fun j => hz _)

theorem exponent_from_census (F K : ℕ → Type)
    [∀ j, Field (F j)] [∀ j, Field (K j)]
    [∀ j, NumberField (F j)] [∀ j, NumberField (K j)]
    [∀ j, Algebra (F j) (K j)]
    [∀ j, Algebra.IsQuadraticExtension (F j) (K j)]
    [∀ j, IsTotallyComplex (K j)]
    (ι : ∀ j, K j ≃ₐ[F j] K j)
    (hdegree : Tendsto (fun j => Module.finrank ℚ (F j)) atTop atTop)
    (hsig : Tendsto (fun j => (nrRealPlaces (F j):ℝ)/(Module.finrank ℚ (F j):ℝ)) atTop (𝓝 0))
    (hunr : ∀ j, FiniteUnramified (F j) (K j))
    (hι : ∀ j, ι j ≠ 1)
    (hb : ∀ j, 0 < nrRealPlaces (F j))
    (hd : ∀ j, Real.log (rootDiscriminant (F j)) ≤ D18.ℓ)
    (hc : ∀ j, Census (ι j) (hι j))
    (hz : ∀ L : Type, ∀ [Field L] [NumberField L], OnLine L) :
    (1.048048 : ℝ) ≤
      limsup (fun n : ℕ => Real.log (Exponent.u n : ℝ) / Real.log (n : ℝ)) atTop :=
  Exponent.lower_bound (sequence_from_census F K ι hdegree hsig hunr hι hb hd hc hz)

end
end UnitDistance.BinaryTower.ProfileDirect
