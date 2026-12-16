module

public import UnitDistance.BinaryTower.Marks
public import UnitDistance.BinaryTower.ProfileSix.Geometry.ArithmeticSequence

@[expose] public section

/-!
# A sequence theorem from arithmetic hypotheses

No exponent is assumed for any set of points. The hypotheses concern a
sequence of unramified quadratic extensions, their signatures, marked
split primes and a one-sided estimate on the relative residue. The
residue estimate only has to hold eventually and tolerates 10⁻⁶ per degree.
-/

namespace UnitDistance.BinaryTower.ProfileSix
open Analytic NumberField NumberField.InfinitePlace
open UnitDistance.NumberFieldAnalysis UnitDistance.RelativeIdealCosets Filter
open scoped Topology Classical
set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2500000
noncomputable section

def error : ℝ := 1/10^6

theorem error_pos : 0 < error := by norm_num [error]

def lowerRate (σ : ℝ) :=
  Six.marked - Six.conservativeTail - error - (1/2-increment)*Six.ℓ +
    (1-increment)*Real.log 2 + (1-σ)*Real.log Real.pi +
    (1-2*σ)*Witness.JCompact + σ*Witness.JPair - 4*error

theorem rate_limit : 22*error < lowerRate (1/2) := by
  have h := Witness.Bounds.geometric_margin (tail := Six.conservativeTail) le_rfl
  unfold Six.margin at h
  have he : increment = Six.increment := by norm_num [increment,Six.increment]
  rw [lowerRate,he]
  unfold error
  linarith

theorem rate_eventually {σ : ℕ → ℝ} (h : Tendsto σ atTop (𝓝 (1/2))) :
    ∀ᶠ j in atTop, 22*error < lowerRate (σ j) := by
  have hc : Continuous lowerRate := by unfold lowerRate; fun_prop
  exact (hc.continuousAt.tendsto.comp h).eventually (lt_mem_nhds rate_limit)

section Field
variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] [Algebra.IsQuadraticExtension F K] [IsTotallyComplex K]
  {S : Type*} [Fintype S] {ι : K ≃ₐ[F] K}

def ResidueBound (F K : Type) [Field F] [Field K] [NumberField F] [NumberField K]
    (v : S → Place) : Prop :=
  Real.log (relativeResidue K F) + ∑ i, loss (v i) ≤
    (Six.conservativeTail + error)*(Module.finrank ℚ F : ℝ)

theorem rate_ge {v : S → Place} (m : Marks v (Module.finrank ℚ F))
    (hd : Real.log (rootDiscriminant F) ≤ Six.ℓ) (hr : ResidueBound F K v) :
    lowerRate (UnitDistance.RelativeUnits.signatureRatio F) ≤
      RelativeUnits.arithmeticRate F K (Witness.finiteRate v (Module.finrank ℚ F)) error := by
  have hm := m.profit (UnitDistance.RelativeUnits.degree_pos_real (F := F)) hr
  have hd' := mul_le_mul_of_nonneg_left hd (show 0 ≤ 1/2-increment by norm_num [increment])
  unfold lowerRate RelativeUnits.arithmeticRate
  linarith

theorem exponential_graph (hunr : FiniteUnramified F K) (hι : ι ≠ 1)
    (hb : 0 < nrRealPlaces F)
    (D : PrimePairFamily ι S) (v : S → Place)
    (hQ : ∀ s, (Ideal.absNorm (D.prime (s, false)).asIdeal : ℝ) = Witness.residueCard (v s))
    (m : Marks v (Module.finrank ℚ F)) (hd : Real.log (rootDiscriminant F) ≤ Six.ℓ)
    (hr : ResidueBound F K v)
    (hs : 22*error < lowerRate (UnitDistance.RelativeUnits.signatureRatio F))
    (hl : 4*Witness.mixedEnergyVarianceConstant ≤ error^2*(Module.finrank ℚ F:ℝ)) :
    ∃ U : Finset ℂ, Real.exp ((Module.finrank ℚ F:ℝ)*(22*error))/(2:ℝ)^(3+increment) ≤
      unitPairs U/(U.card:ℝ)^exponent := by
  have hpos := UnitDistance.RelativeUnits.degree_pos_real (F := F)
  obtain ⟨U,_,hU⟩ := SIntegerCRT.witnessSInteger_exponential_graph hunr hι hb D v hQ
    (m.period hpos) hd error_pos hl
  refine ⟨U,le_trans ?_ hU⟩
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (hs.le.trans (rate_ge m hd hr)) hpos.le)) (by positivity)
end Field

theorem sequence (F K : ℕ → Type)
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
    (hr : ∀ᶠ j in atTop, ResidueBound (F j) (K j) (v j)) : Target := by
  have hl : ∀ᶠ j in atTop, 4*Witness.mixedEnergyVarianceConstant ≤
      error^2*(Module.finrank ℚ (F j):ℝ) :=
    (hdegree.const_mul_atTop (pow_pos error_pos 2)).eventually (eventually_ge_atTop _)
  apply target_of_eventual_exponential_graphs _ hdegree
    (show 0 < 22*error by have := error_pos; positivity)
    (show 0 < (2:ℝ)^(3+increment) by positivity)
  filter_upwards [hl,rate_eventually hsig,hr] with j hj hs hr'
  exact exponential_graph (hunr j) (hι j) (hb j) (D j) (v j) (hQ j) (m j) (hd j) hr' hs hj

end
end UnitDistance.BinaryTower.ProfileSix
