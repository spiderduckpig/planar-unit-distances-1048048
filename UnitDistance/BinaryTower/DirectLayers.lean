module

public import UnitDistance.BinaryTower.DirectFibers
public import UnitDistance.BinaryTower.RelativeOrbit
public import UnitDistance.BinaryTower.LayerExponent

@[expose] public section

/-! Construct the fixed fields and the complete prime list from extensions
of the explicit degree-eighteen base. Only two marks and two dyads occur. -/
namespace UnitDistance.BinaryTower.ProfileDirect
open ProfileSix (overFixed overFixed_ne NegatesI forget Doubled conj_ne negates_i
  totally_complex separated_orbit signature_bound sparse_signature)
open Involutions
open Direct (B)
open Analytic NumberField NumberField.InfinitePlace NumberField.ComplexEmbedding
open UnitDistance.GaloisConjugation UnitDistance.NumberFieldAnalysis Filter
open Octic.Critical
open scoped Topology Classical
set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2900000
set_option backward.isDefEq.respectTransparency false
noncomputable section


variable {K : Type} [Field K] [NumberField K] [Algebra B K]

def Restricts (c : Gal(K/ℚ)) : Prop :=
  ∀ x : B, c (algebraMap B K x) = algebraMap B K (Direct.j x)

theorem Restricts.integers {c : Gal(K/ℚ)} (h : Restricts c) :
    Extends (overFixed c) := by
  intro x
  apply IsFractionRing.injective (𝓞 K) K
  change c (algebraMap (𝓞 K) K (algebraMap (𝓞 B) (𝓞 K) x)) =
    algebraMap (𝓞 K) K (algebraMap (𝓞 B) (𝓞 K) (Direct.Descent.c x))
  rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply (𝓞 B) B K,IsScalarTower.algebraMap_apply (𝓞 B) B K]
  exact h x.val

theorem Restricts.stable {φ : K →+* ℂ} {c : Gal(K/ℚ)} (h : Restricts c)
    (hc : IsConj φ c) (g : Gal(K/B)) :
    ∃ z, forget B K z = c * forget B K g * c := by
  let v := c * forget B K g * c
  have he (b : B) : v (algebraMap B K b) = algebraMap B K b := by
    change c (g (c (algebraMap B K b))) = algebraMap B K b
    rw [h,g.commutes,← h]
    exact DFunLike.congr_fun (ProfileSix.conj_square hc) _
  exact ⟨{v.toRingEquiv with commutes' := he},rfl⟩

structure Layer {K : Type} [Field K] [NumberField K] [Algebra B K]
    (φ : K →+* ℂ) (c : Gal(K/ℚ)) (n : ℕ) : Prop where
  physical : IsConj φ c
  restricts : Restricts c
  imaginary : ∃ x : K, x^2 = -1
  marked : ∀ i, Doubled K (marks i)
  different : Ramification.Control K dyads
  many : n ≤ (orbit (forget B K) c).card

theorem sequence_from_layers (K : ℕ → Type)
    [∀ j, Field (K j)] [∀ j, NumberField (K j)] [∀ j, Algebra B (K j)]
    [∀ j, IsGalois B (K j)]
    (φ : ∀ j, K j →+* ℂ) (c : ∀ j, Gal(K j/ℚ))
    (h : ∀ j, Layer (φ j) (c j) (j+1))
    (hz : ∀ L : Type, ∀ [Field L] [NumberField L], OnLine L) :
    Target := by
  let F : ℕ → Type := fun j => fixedField (K j) (c j)
  let _ : ∀ j, Field (F j) := fun j => inferInstanceAs (Field (fixedField (K j) (c j)))
  let _ : ∀ j, NumberField (F j) := fun j => inferInstanceAs (NumberField (fixedField (K j) (c j)))
  let _ : ∀ j, Algebra (F j) (K j) := fun j =>
    inferInstanceAs (Algebra (fixedField (K j) (c j)) (K j))
  choose x hx using fun j => (h j).imaginary
  let _ : ∀ j, IsTotallyComplex (K j) := fun j => totally_complex (x j) (hx j)
  have hne (j : ℕ) : c j ≠ 1 := conj_ne (h j).physical (x j) (hx j)
  let _ : ∀ j, Algebra.IsQuadraticExtension (F j) (K j) := fun j =>
    ⟨relativeDegree_eq_two (φ j) (c j) (h j).physical (hne j)⟩
  have hp (j : ℕ) : 0 < nrRealPlaces (F j) :=
    nrRealPlaces_pos (φ j) (c j) (h j).physical
  have hi (j : ℕ) : NegatesI (overFixed (c j)) :=
    ⟨x j,hx j,negates_i (h j).physical (x j) (hx j)⟩
  have hu (j : ℕ) : FiniteUnramified (F j) (K j) :=
    no_inertia _ (overFixed_ne (hne j)) (hi j) (h j).restricts.integers
  have hsig (j : ℕ) : nrRealPlaces (F j)*(j+1) ≤ Module.finrank ℚ (F j) := by
    obtain ⟨g,he,hs⟩ := separated_orbit B (c j)
    have hg : j+1 ≤ g.card := by rw [he]; exact (h j).many
    exact (Nat.mul_le_mul_left _ hg).trans (signature_bound (h j).physical (hne j) g hs)
  have hdeg : Tendsto (fun j => Module.finrank ℚ (F j)) atTop atTop := by
    refine tendsto_atTop_mono (fun j => ?_) tendsto_id
    exact le_trans (Nat.le_succ _) ((Nat.le_mul_of_pos_left _ (hp j)).trans (hsig j))
  refine sequence_from_census F K (fun j => overFixed (c j)) hdeg (sparse_signature F hsig)
    hu (fun j => overFixed_ne (hne j)) hp ?_ ?_ hz
  · intro j
    rw [← rootDiscriminant_eq_of_finiteUnramified (F j) (K j) (hu j)]
    exact Ramification.bound Direct.degree_B Direct.disc_B dyads norm_dyads (h j).different
  · intro j
    exact census _ (overFixed_ne (hne j)) (h j).restricts.integers (h j).marked

theorem exponent_from_layers (K : ℕ → Type)
    [∀ j, Field (K j)] [∀ j, NumberField (K j)] [∀ j, Algebra B (K j)]
    [∀ j, IsGalois B (K j)]
    (φ : ∀ j, K j →+* ℂ) (c : ∀ j, Gal(K j/ℚ))
    (h : ∀ j, Layer (φ j) (c j) (j+1))
    (hz : ∀ L : Type, ∀ [Field L] [NumberField L], OnLine L) :
    (1.048048 : ℝ) ≤
      limsup (fun n : ℕ => Real.log (Exponent.u n : ℝ) / Real.log (n : ℝ)) atTop :=
  Exponent.lower_bound (sequence_from_layers K φ c h hz)

end
end UnitDistance.BinaryTower.ProfileDirect
