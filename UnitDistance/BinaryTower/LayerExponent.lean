module

public import UnitDistance.BinaryTower.Reciprocal

@[expose] public section

/-!
# The remaining hypotheses on the construction

The base has six marked prime ideals and the reciprocal generator.
The extension only needs to be given at arbitrarily large finite
separation. Its fixed field, the prime list, quantitative signature
and residue estimate are all constructed or deduced below.
-/
namespace UnitDistance.BinaryTower.ProfileSix
open Analytic NumberField NumberField.InfinitePlace NumberField.ComplexEmbedding
open UnitDistance.GaloisConjugation UnitDistance.NumberFieldAnalysis Filter
open Octic.Critical
open scoped Topology Classical
set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2900000
set_option backward.isDefEq.respectTransparency false
noncomputable section

variable {B : Type} [Field B] [NumberField B]

structure Layer (M : BaseData B) {K : Type} [Field K] [NumberField K] [Algebra B K]
    (φ : K →+* ℂ) (c : Gal(K/ℚ)) (n : ℕ) : Prop where
  physical : IsConj φ c
  imaginary : ∃ x : K, x^2 = -1
  reciprocal : Reciprocal M c
  seven : ∀ i, Doubled K (M.seven i)
  eleven : ∀ i, Doubled K (M.eleven i)
  root : Real.log (rootDiscriminant K) ≤ Six.ℓ
  many : ∃ g : Finset Gal(K/B), n ≤ g.card ∧ Separated c g

theorem sparse_signature (F : ℕ → Type) [∀ j, Field (F j)] [∀ j, NumberField (F j)]
    (h : ∀ j, nrRealPlaces (F j)*(j+1) ≤ Module.finrank ℚ (F j)) :
    Tendsto (fun j => (nrRealPlaces (F j):ℝ)/(Module.finrank ℚ (F j):ℝ)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun j => by positivity) (fun j => ?_)
  have hd := UnitDistance.RelativeUnits.degree_pos_real (F:=F j)
  rw [div_le_div_iff₀ hd (by positivity),one_mul]
  exact_mod_cast h j

theorem exponent_from_layers (M : BaseData B) (K : ℕ → Type)
    [∀ j, Field (K j)] [∀ j, NumberField (K j)] [∀ j, Algebra B (K j)]
    (φ : ∀ j, K j →+* ℂ) (c : ∀ j, Gal(K j/ℚ))
    (h : ∀ j, Layer M (φ j) (c j) (j+1))
    (hz : ∀ L : Type, ∀ [Field L] [NumberField L], OnLine L) :
    (1.04641 : ℝ) ≤
      limsup (fun n : ℕ => Real.log (Exponent.u n : ℝ) / Real.log (n : ℝ)) atTop := by
  let F : ℕ → Type := fun j => fixedField (K j) (c j)
  letI : ∀ j, Field (F j) := fun j => inferInstanceAs (Field (fixedField (K j) (c j)))
  letI : ∀ j, NumberField (F j) := fun j => inferInstanceAs (NumberField (fixedField (K j) (c j)))
  letI : ∀ j, Algebra (F j) (K j) := fun j =>
    inferInstanceAs (Algebra (fixedField (K j) (c j)) (K j))
  choose x hx using fun j => (h j).imaginary
  letI : ∀ j, IsTotallyComplex (K j) := fun j => totally_complex (x j) (hx j)
  have hne (j : ℕ) : c j ≠ 1 := conj_ne (h j).physical (x j) (hx j)
  letI : ∀ j, Algebra.IsQuadraticExtension (F j) (K j) := fun j =>
    ⟨relativeDegree_eq_two (φ j) (c j) (h j).physical (hne j)⟩
  have hp (j : ℕ) : 0 < nrRealPlaces (F j) :=
    nrRealPlaces_pos (φ j) (c j) (h j).physical
  have hi (j : ℕ) : NegatesI (overFixed (c j)) :=
    ⟨x j,hx j,negates_i (h j).physical (x j) (hx j)⟩
  have hu (j : ℕ) : FiniteUnramified (F j) (K j) :=
    M.unramified (c j) (hne j) (hi j) (h j).reciprocal
  have hsig (j : ℕ) : nrRealPlaces (F j)*(j+1) ≤ Module.finrank ℚ (F j) := by
    obtain ⟨g,hg,hs⟩ := (h j).many
    exact (Nat.mul_le_mul_left _ hg).trans (signature_bound (h j).physical (hne j) g hs)
  have hdeg : Tendsto (fun j => Module.finrank ℚ (F j)) atTop atTop := by
    refine tendsto_atTop_mono (fun j => ?_) tendsto_id
    exact le_trans (Nat.le_succ _) ((Nat.le_mul_of_pos_left _ (hp j)).trans (hsig j))
  refine exponent_from_census F K (fun j => overFixed (c j)) hdeg (sparse_signature F hsig)
    hu (fun j => overFixed_ne (hne j)) hp ?_ hi ?_ hz
  · intro j
    rw [← rootDiscriminant_eq_of_finiteUnramified (F j) (K j) (hu j)]
    exact (h j).root
  · intro j
    exact M.toMarking.counts (K j) (h j).seven (h j).eleven

end
end UnitDistance.BinaryTower.ProfileSix
