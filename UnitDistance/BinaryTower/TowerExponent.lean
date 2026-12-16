module

public import UnitDistance.BinaryTower.PairDebit

@[expose] public section

/-!
# Reduction to an arithmetic tower and critical-line inputs

The logarithmic residue bound is a conclusion here. The prime condition
requires coverage of the small split places. Primes fixed by the quadratic
involution require no estimate.
-/
namespace UnitDistance.BinaryTower.ProfileSix
open Analytic NumberField NumberField.InfinitePlace
open UnitDistance.NumberFieldAnalysis UnitDistance.RelativeIdealCosets Filter
open scoped Topology Classical
set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2500000
noncomputable section

open Octic.Critical Debit Increment

theorem exponent_from_tower (F K : ℕ → Type)
    [∀ j, Field (F j)] [∀ j, Field (K j)]
    [∀ j, NumberField (F j)] [∀ j, NumberField (K j)]
    [∀ j, Algebra (F j) (K j)]
    [∀ j, Algebra.IsQuadraticExtension (F j) (K j)]
    [∀ j, IsTotallyComplex (K j)]
    (S : ℕ → Type*) [∀ j, Fintype (S j)]
    (ι : ∀ j, K j ≃ₐ[F j] K j) (D : ∀ j, PrimePairFamily (ι j) (S j))
    (v : ∀ j, S j → Place)
    (hdegree : Tendsto (fun j => Module.finrank ℚ (F j)) atTop atTop)
    (hsig : Tendsto (fun j => UnitDistance.RelativeUnits.signatureRatio (F j)) atTop (𝓝 (1/2)))
    (hunr : ∀ j, FiniteUnramified (F j) (K j))
    (hι : ∀ j, ι j ≠ 1)
    (hb : ∀ j, 0 < nrRealPlaces (F j))
    (hQ : ∀ j s, (Ideal.absNorm ((D j).prime (s, false)).asIdeal : ℝ) = Witness.residueCard (v j s))
    (m : ∀ j, Marks (v j) (Module.finrank ℚ (F j)))
    (hd : ∀ j, Real.log (rootDiscriminant (F j)) ≤ Six.ℓ)
    (hJ : ∀ j, Covers (K j) (F j) (primes (D j)))
    (hz : ∀ j, OnLine (K j)) (hf : ∀ j, OnLine (F j)) :
    (1.04641 : ℝ) ≤
      limsup (fun n : ℕ => Real.log (Exponent.u n : ℝ) / Real.log (n : ℝ)) atTop := by
  have hquad : ∀ j, Module.finrank (F j) (K j) = 2 :=
    fun j => Algebra.IsQuadraticExtension.finrank_eq_two (F j) (K j)
  have hdK : ∀ j, Real.log (rootDiscriminant (K j)) ≤ Six.ℓ := by
    intro j
    rw [rootDiscriminant_eq_of_finiteUnramified (F j) (K j) (hunr j)]
    exact hd j
  have ht : Tendsto (fun j => (Module.finrank ℚ (F j) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hdegree
  have htk : Tendsto (fun j => Module.finrank ℚ (K j)) atTop atTop := by
    apply tendsto_atTop_mono _ hdegree
    intro j
    have he := Module.finrank_mul_finrank ℚ (F j) (K j)
    rw [hquad] at he
    omega
  obtain ⟨s,hs,hrel⟩ := shift K F hquad ht hz hf hdK hd
  refine exponent_from_fields F K S ι D v ht hsig hunr hι hb hQ m hd ?_
  filter_upwards [hrel,zeta_eventually K htk (fun j =>
    IsTotallyComplex.nrRealPlaces_eq_zero (K j)) hdK hz hs] with j hr hζ
  exact residue_bound (D j) (v j) (hQ j) (hJ j) hs hr hζ

end
end UnitDistance.BinaryTower.ProfileSix
