module

public import UnitDistance.MixedTower.Layers.Approx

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
  {U : Type} [Group U] [Fintype U] {v : Place B} {P : PrimeFiber B K v}

namespace Comparison
variable (c : Comparison B P.1 R U)

theorem transfer (a : R) (ha : a ∉ maximalIdeal R) (d : ℕ)
    (hd : ∏ σ ∈ Finset.univ.erase (1 : U), (a - c.action σ a) ∉ maximalIdeal R ^ (d+1))
    (Q : PrimeFiber B K v) :
    ¬ Q.1.asIdeal ^ (d+1) ∣ differentIdeal (𝓞 B) (𝓞 K) := by
  obtain ⟨y,hy,hg⟩ := c.approx a (d+1)
  apply different_bound_conjugates P y
  intro hm
  have ht := c.power _ _ hm
  rw [derivativeProduct,map_prod] at ht
  let S := Finset.univ.erase (1 : Gal(K/B))
  let T := (Finset.univ.erase (1 : U)).image c.f
  have hs : T ⊆ S := by
    intro g h
    obtain ⟨σ,hσ,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_erase.mpr ⟨(map_ne_one_iff c.f c.inj).mpr
      (Finset.mem_erase.mp hσ).1,Finset.mem_univ _⟩
  let f := fun σ : Gal(K/B) => c.j (y - σ • y)
  change ∏ σ ∈ S, f σ ∈ maximalIdeal R ^ (d+1) at ht
  rw [← Finset.prod_sdiff hs] at ht
  have hu : IsUnit (∏ σ ∈ S \ T, f σ) := by
    by_contra hu
    obtain ⟨σ,hσ,hx⟩ := Ideal.IsPrime.prod_mem_iff.mp
      (show (∏ σ ∈ S \ T, f σ) ∈ maximalIdeal R from hu)
    obtain ⟨hs,ht⟩ := Finset.mem_sdiff.mp hσ
    have hσ' : σ ∉ Set.range c.f := by
      rintro ⟨τ,rfl⟩
      apply ht
      exact Finset.mem_image.mpr ⟨τ, Finset.mem_erase.mpr ⟨(map_ne_one_iff c.f c.inj).mp
        (Finset.mem_erase.mp hs).1,Finset.mem_univ _⟩,rfl⟩
    have hym : c.j y ∈ maximalIdeal R := by
      apply (c.mem _).mpr
      simpa only [sub_add_cancel] using P.1.asIdeal.add_mem ((c.mem _).mp hx) (hg σ hσ')
    have hy' : c.j y - a ∈ maximalIdeal R := by
      simpa only [pow_one] using Ideal.pow_le_pow_right (show 1 ≤ d+1 by omega) hy
    exact ha (by simpa only [sub_sub_cancel] using (maximalIdeal R).sub_mem hym hy')
  rw [Ideal.unit_mul_mem_iff_mem _ hu] at ht
  dsimp only [T] at ht
  rw [Finset.prod_image c.inj.injOn] at ht
  exact c.inside y a _ hy hd (by simpa only [f,map_sub] using ht)

end Comparison

end UnitDistance.MixedTower.Layers
