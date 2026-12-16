module

public import UnitDistance.BinaryTower.SixTail
public import UnitDistance.RelativeHeckeComparison

@[expose] public section

/-!
# A bound with deductions for all small norms

No limits of prime densities are assumed. If the inequality were to
fail infinitely often, take a subsequence and then apply the Gaussian
budget to its limiting frequencies. The strict bound in SixTail permits
this step at any fixed abscissa above one.
-/
namespace UnitDistance.BinaryTower.Debit
open Analytic NumberFieldAnalysis Octic.Critical
open NumberField Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
noncomputable section

def debit (K : Type) [Field K] [NumberField K] (s : ℝ) :=
  finiteDebit (fun q => normalizedPrimeNormCount K (q+2)) s

def zetaRate (K : Type) [Field K] [NumberField K] (s : ℝ) :=
  Real.log (dedekindZeta K s).re / (Module.finrank ℚ K : ℝ)

variable (K F : ℕ → Type)
    [∀ j, Field (K j)] [∀ j, NumberField (K j)]
    [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra (F j) (K j)]

theorem zeta_eventually
    (hd : Tendsto (fun j => Module.finrank ℚ (K j)) atTop atTop)
    (hc : ∀ j, InfinitePlace.nrRealPlaces (K j) = 0)
    (hr : ∀ j, Real.log (rootDiscriminant (K j)) ≤ Six.ℓ)
    (hz : ∀ j, OnLine (K j))
    {s : ℝ} (hs : 1 < s) :
    ∀ᶠ j in atTop, zetaRate (K j) s < debit (K j) s + 1/100000 := by
  by_contra h
  have hf : ∃ᶠ j in atTop, debit (K j) s + 1/100000 ≤ zetaRate (K j) s := by
    simpa only [not_lt] using (Filter.not_eventually.mp h)
  obtain ⟨u,hu,he⟩ := Filter.exists_seq_forall_of_frequently hf
  obtain ⟨β,φ,hφ,hβ,hn,hl⟩ :=
    exists_subsequence_normalized_dedekindZeta_limits (fun i => K (u i))
  have ht : Tendsto (fun i => u (φ i)) atTop atTop := hu.comp hφ.tendsto_atTop
  obtain ⟨hsum,hcap⟩ := budget (fun i => K (u (φ i))) β hn
    (hd.comp ht) (.of_forall fun _ => hc _) (.of_forall fun _ => hr _)
    (.of_forall fun _ => hz _)
  have hi (T : Finset ℕ) :
      Tendsto (fun i => ∑ q ∈ T, normalizedPrimeNormCount (K (u (φ i))) (q+2) *
        primeEulerLog (q+2) s) atTop (𝓝 (∑ q ∈ T, β q * primeEulerLog (q+2) s)) :=
    tendsto_finsetSum T (fun q _ => (hn q).mul_const (primeEulerLog (q+2) s))
  have hm : Tendsto (fun i => debit (K (u (φ i))) s) atTop (𝓝 (finiteDebit β s)) := hi small
  exact (charge β hβ hsum hcap hs).not_ge
    (le_of_tendsto_of_tendsto (hm.add_const (1/100000)) (hl s hs) (.of_forall fun i => he (φ i)))

def rel (K F : Type) [Field K] [Field F] [NumberField K] [NumberField F] :=
  Real.log (relativeResidue K F) / (Module.finrank ℚ F : ℝ)

end
end UnitDistance.BinaryTower.Debit
