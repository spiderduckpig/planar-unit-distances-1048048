module

public import UnitDistance.MixedTower.Layers.Global

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
open NumberField IsDedekindDomain UnitDistance.NumberFieldAnalysis
open scoped Classical
namespace UnitDistance.MixedTower.Layers

variable {B K : Type} [Field B] [NumberField B] [Field K] [NumberField K] [Algebra B K]

open scoped Pointwise
open IsLocalRing

variable [IsGalois B K] {R : Type} [CommRing R] [IsLocalRing R]
  {U : Type} [Group U] [Fintype U]

/-- A completion model at P, including its decomposition subgroup. -/
structure Comparison (B : Type) [Field B] [NumberField B] [Algebra B K] [IsGalois B K]
    (P : Place K) (R U : Type) [CommRing R] [IsLocalRing R] [Group U] where
  j : 𝓞 K →+* R
  mem : ∀ x, j x ∈ maximalIdeal R ↔ x ∈ P.asIdeal
  dense : ∀ a : R, ∀ n : ℕ, ∃ x : 𝓞 K, j x - a ∈ maximalIdeal R ^ n
  f : U →* Gal(K/B)
  inj : Function.Injective f
  cover : ∀ g : Gal(K/B), g • P.asIdeal = P.asIdeal → g ∈ Set.range f
  action : U → R ≃+* R
  compatible : ∀ σ x, j (f σ • x) = action σ (j x)

namespace Comparison
variable {P : Place K} (c : Comparison B P R U)

theorem power (x : 𝓞 K) (n : ℕ) (h : x ∈ P.asIdeal ^ n) : c.j x ∈ maximalIdeal R ^ n := by
  have hle : P.asIdeal ≤ (maximalIdeal R).comap c.j := fun y hy => (c.mem y).mpr hy
  exact Ideal.le_comap_pow _ n (pow_le_pow_left' hle n h)

theorem adjust (x : 𝓞 K) (n : ℕ) :
    ∃ y : 𝓞 K, y - x ∈ P.asIdeal ^ n ∧
      ∀ g : Gal(K/B), g ∉ Set.range c.f → g • y ∈ P.asIdeal := by
  let V := (Finset.univ : Finset Gal(K/B)).filter (fun g => g ∉ Set.range c.f)
  let J := ∏ g ∈ V, g⁻¹ • P.asIdeal
  have : P.asIdeal.IsMaximal := P.isPrime.isMaximal P.ne_bot
  have hc : IsCoprime (P.asIdeal ^ n) J := by
    apply IsCoprime.pow_left
    apply IsCoprime.prod_right
    intro g hg
    have hi : P.asIdeal ≠ g⁻¹ • P.asIdeal := by
      intro he
      apply (Finset.mem_filter.mp hg).2
      exact c.cover g (by rw [he,smul_inv_smul]; exact he)
    have hm : (g⁻¹ • P.asIdeal).IsMaximal := by
      rw [Ideal.pointwise_smul_def]
      exact (Ideal.isMaximal_map_iff_of_bijective _ (MulAction.bijective g⁻¹)).mpr inferInstance
    exact Ideal.isCoprime_of_isMaximal hi
  obtain ⟨a,ha,b,hb,he⟩ := Ideal.isCoprime_iff_exists.mp hc
  refine ⟨x*b,?_,?_⟩
  · rw [show x*b-x = -(x*a) by linear_combination x * he]
    exact (P.asIdeal ^ n).neg_mem ((P.asIdeal ^ n).mul_mem_left _ ha)
  · intro g hg
    apply Ideal.mem_inv_pointwise_smul_iff.mp
    apply Ideal.dvd_iff_le.mp (show g⁻¹ • P.asIdeal ∣ J from
      Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩))
    exact J.mul_mem_left _ hb

theorem approx (a : R) (n : ℕ) :
    ∃ y : 𝓞 K, c.j y - a ∈ maximalIdeal R ^ n ∧
      ∀ g : Gal(K/B), g ∉ Set.range c.f → g • y ∈ P.asIdeal := by
  obtain ⟨x,hx⟩ := c.dense a n
  obtain ⟨y,hy,hg⟩ := c.adjust x n
  have he := c.power _ n hy
  rw [map_sub] at he
  exact ⟨y,by simpa only [sub_add_sub_cancel] using (maximalIdeal R ^ n).add_mem he hx,hg⟩

theorem stable (φ : R ≃+* R) {x : R} {n : ℕ} (hx : x ∈ maximalIdeal R ^ n) :
    φ x ∈ maximalIdeal R ^ n := by
  have hle : maximalIdeal R ≤ (maximalIdeal R).comap φ := by
    intro y hy
    intro hu
    apply hy
    simpa using (show IsUnit (φ y) from hu).map φ.symm
  exact Ideal.le_comap_pow _ n (pow_le_pow_left' hle n hx)

theorem inside (y : 𝓞 K) (a : R) (n : ℕ) (hy : c.j y - a ∈ maximalIdeal R ^ n)
    (ha : ∏ σ ∈ Finset.univ.erase (1 : U), (a - c.action σ a) ∉ maximalIdeal R ^ n) :
    ∏ σ ∈ Finset.univ.erase (1 : U), (c.j y - c.j (c.f σ • y)) ∉ maximalIdeal R ^ n := by
  let π := Ideal.Quotient.mk (maximalIdeal R ^ n)
  have eq : π (c.j y) = π a := Ideal.Quotient.eq.mpr hy
  have eq' (σ) : π (c.j (c.f σ • y)) = π (c.action σ a) := by
    rw [c.compatible]
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub]
    exact stable _ hy
  intro he
  apply ha
  rw [← Ideal.Quotient.eq_zero_iff_mem] at he ⊢
  change π _ = 0 at he ⊢
  simpa only [map_prod,map_sub,eq,eq'] using he

end Comparison
end UnitDistance.MixedTower.Layers
