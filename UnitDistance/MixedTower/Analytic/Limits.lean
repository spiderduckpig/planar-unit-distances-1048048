module

public import UnitDistance.MixedTower.Analytic.Charge
public import UnitDistance.MixedTower.Geometry.WitnessPrimePairs

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-!
# An eventual zeta ceiling without a fixed base

The argument works on arbitrary growing sequences. In particular it does
not require inclusions between the fields or normality over the rationals.
-/

noncomputable section
open NumberField Filter Topology
namespace UnitDistance.MixedTower
open NumberFieldAnalysis Octic.Critical

def Sparse (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ q : ℕ, 1 < q → q < 3500000 → q ≠ 81 → q ≠ 25 → q ≠ 2401 →
    q ≠ 256 → primeNormCount K q = 0

/-- Below the cutoff, allow the four prescribed norms and the charged exceptions. -/
def GapSparse (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ q : ℕ, 1 < q → q < 150000000000 → q ≠ 81 → q ≠ 25 → q ≠ 2401 →
    q ≠ 256 → q ∉ Detector.exceptions → primeNormCount K q = 0

structure UpperCounts (K : Type) [Field K] [NumberField K] (t : ℝ) : Prop where
  three : normalizedPrimeNormCount K 81 = 1/32
  five : normalizedPrimeNormCount K 25 = 1/16
  seven : normalizedPrimeNormCount K 2401 = 1/4
  two : normalizedPrimeNormCount K 256 ≤ (5 + 1/40)/32768 + 200*t

namespace Analytic

variable (Ks : ℕ → Type) [∀ j, Field (Ks j)] [∀ j, NumberField (Ks j)]

theorem some_log_small
    (hdegree : Tendsto (fun j => Module.finrank ℚ (Ks j)) atTop atTop)
    (hcomplex : ∀ j, InfinitePlace.nrRealPlaces (Ks j) = 0)
    (hdisc : ∀ j, Real.log (rootDiscriminant (Ks j)) ≤ Witness.logRD)
    {t : ℝ} (ht0 : 0 ≤ t) (hlocal : ∀ j, UpperCounts (Ks j) t)
    (hsparse : ∀ j, GapSparse (Ks j))
    (hz : ∀ j, OnLine (Ks j)) {s : ℝ} (hs : 1 < s) :
    ∃ j, Real.log (dedekindZeta (Ks j) s).re / (Module.finrank ℚ (Ks j) : ℝ)
      < 30443525/10000000000 + t := by
  obtain ⟨beta,φ,hφ,hb,hcounts,hl⟩ :=
    exists_subsequence_normalized_dedekindZeta_limits Ks
  obtain ⟨hsum,hcap⟩ := budget (fun j => Ks (φ j)) beta hcounts
    (hdegree.comp hφ.tendsto_atTop) (.of_forall fun j => hcomplex (φ j))
    (.of_forall fun j => hdisc (φ j)) (.of_forall fun j => hz (φ j))
  have h2 : beta 254 ≤ (5 + 1/40)/32768 + 200*t :=
    le_of_tendsto (hcounts 254) (.of_forall fun j => (hlocal (φ j)).two)
  have he (q : ℕ) {v : ℝ} (hv : ∀ j, normalizedPrimeNormCount (Ks j) (q+2) = v) :
      beta q = v := by
    refine tendsto_nhds_unique (hcounts q) ?_
    simp only [hv]
    exact tendsto_const_nhds
  have ht (q : ℕ) (hq : q+2 < 150000000000) (a : q+2 ≠ 81) (b : q+2 ≠ 25)
      (c : q+2 ≠ 2401) (d : q+2 ≠ 256) (hx : q+2 ∉ Detector.exceptions) : beta q = 0 := by
    apply he q
    intro j
    simp [normalizedPrimeNormCount, hsparse j (q+2) (by omega) hq a b c d hx]
  have h := charge ht0 beta hb (he 79 fun j => (hlocal j).three)
    (he 23 fun j => (hlocal j).five) (he 2399 fun j => (hlocal j).seven)
    h2 ht hsum hcap hs
  obtain ⟨j,hj⟩ := ((hl s hs).eventually (gt_mem_nhds h)).exists
  exact ⟨φ j,hj⟩

theorem eventual_log_small
    (hdegree : Tendsto (fun j => Module.finrank ℚ (Ks j)) atTop atTop)
    (hcomplex : ∀ j, InfinitePlace.nrRealPlaces (Ks j) = 0)
    (hdisc : ∀ j, Real.log (rootDiscriminant (Ks j)) ≤ Witness.logRD)
    {t : ℝ} (ht0 : 0 ≤ t) (hlocal : ∀ j, UpperCounts (Ks j) t)
    (hsparse : ∀ j, GapSparse (Ks j))
    (hz : ∀ j, OnLine (Ks j)) {s : ℝ} (hs : 1 < s) :
    ∀ᶠ j in atTop, Real.log (dedekindZeta (Ks j) s).re / (Module.finrank ℚ (Ks j) : ℝ)
      < 30443525/10000000000 + t := by
  by_contra h
  obtain ⟨n,hm,hbad⟩ := exists_seq_forall_of_frequently (Filter.not_eventually.mp h)
  obtain ⟨j,hj⟩ := some_log_small (fun j => Ks (n j)) (hdegree.comp hm)
    (fun j => hcomplex (n j)) (fun j => hdisc (n j)) ht0 (fun j => hlocal (n j))
    (fun j => hsparse (n j)) (fun j => hz (n j)) hs
  exact hbad j hj

end Analytic
end UnitDistance.MixedTower
