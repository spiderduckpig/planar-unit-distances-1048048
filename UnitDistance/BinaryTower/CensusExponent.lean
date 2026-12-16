module

public import UnitDistance.BinaryTower.NoFixed

@[expose] public section

/-! The only prime data needed at a layer are a minimum norm, lower
bounds on two ordinary counts, and the conjugation action on i. -/
namespace UnitDistance.BinaryTower.ProfileSix
open Analytic NumberField NumberField.InfinitePlace
open UnitDistance.NumberFieldAnalysis UnitDistance.RelativeIdealCosets Filter
open Octic.Critical
open scoped Topology Classical
set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2500000
noncomputable section

theorem signature_limit (F : ℕ → Type) [∀ j, Field (F j)] [∀ j, NumberField (F j)]
    (hs : Tendsto (fun j => (nrRealPlaces (F j):ℝ)/(Module.finrank ℚ (F j):ℝ)) atTop (𝓝 0)) :
    Tendsto (fun j => UnitDistance.RelativeUnits.signatureRatio (F j)) atTop (𝓝 (1/2)) := by
  have he (j : ℕ) : UnitDistance.RelativeUnits.signatureRatio (F j) =
      (1 - (nrRealPlaces (F j) : ℝ)/(Module.finrank ℚ (F j):ℝ))/2 := by
    have ht : (nrRealPlaces (F j) : ℝ) + 2*nrComplexPlaces (F j) = Module.finrank ℚ (F j) := by
      exact_mod_cast card_add_two_mul_card_eq_rank (F j)
    have hp := UnitDistance.RelativeUnits.degree_pos_real (F:=F j)
    unfold UnitDistance.RelativeUnits.signatureRatio
    field_simp
    linarith only [ht]
  simp only [he]
  simpa using (hs.const_sub 1).div_const 2

def Counts (F K : Type) [Field F] [Field K] [NumberField F] [NumberField K] : Prop :=
  (∀ P : Debit.Prime K, 49 ≤ Debit.norm P) ∧
  ∃ n : ℕ, Module.finrank ℚ F = 24*n ∧
    4*n ≤ primeNormCount K 2401 ∧ 2*n ≤ primeNormCount K 14641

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
    (hd : ∀ j, Real.log (rootDiscriminant (F j)) ≤ Six.ℓ)
    (hi : ∀ j, NegatesI (ι j))
    (hc : ∀ j, Counts (F j) (K j))
    (hz : ∀ L : Type, ∀ [Field L] [NumberField L], OnLine L) :
    (1.04641 : ℝ) ≤
      limsup (fun n : ℕ => Real.log (Exponent.u n : ℝ) / Real.log (n : ℝ)) atTop := by
  have data (j : ℕ) : Census (ι j) := by
    have hf := free_marks (ι j) (hι j) (hi j)
    exact ⟨(hc j).1,hf.1,hf.2,(hc j).2⟩
  choose v hv hm using fun j => marked_list (ι j) (hι j) (data j)
  exact exponent_from_tower F K (fun j => ListIndex (ι j) (hι j)) ι
    (fun j => listFamily (ι j) (hι j)) v hdegree (signature_limit F hsig) hunr hι hb hv
    (fun j => (hm j).some) hd (fun j => list_covers (ι j) (hι j) (hc j).1)
    (fun j => hz _) (fun j => hz _)

end
end UnitDistance.BinaryTower.ProfileSix
