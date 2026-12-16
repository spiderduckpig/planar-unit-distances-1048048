module

public import UnitDistance.MixedTower.Layers.Hilbert
public import UnitDistance.Upstream.Yamaguchi.ValuedFieldTheory.Ramification.HilbertRamification.Dedekind.Basic

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
open NumberField IsDedekindDomain UnitDistance.NumberFieldAnalysis
open scoped Classical
namespace UnitDistance.MixedTower.Layers

variable {B K : Type} [Field B] [NumberField B] [Field K] [NumberField K] [Algebra B K]

open HilbertRamification.Dedekind
open IsLocalRing
open scoped Pointwise

variable [IsGalois B K] {v : Place B} (P Q : PrimeFiber B K v)

theorem ramification (P Q : PrimeFiber B K v) :
    Nat.card (P.1.asIdeal.inertia Gal(K/B)) = Q.1.asIdeal.ramificationIdx (𝓞 B) := by
  have := primeFiber_liesOver B K v P
  have := primeFiber_liesOver B K v Q
  have := P.1.isPrime
  have := Q.1.isPrime
  have : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  have : P.1.asIdeal.IsMaximal := P.1.isPrime.isMaximal P.1.ne_bot
  have : Q.1.asIdeal.IsMaximal := Q.1.isPrime.isMaximal Q.1.ne_bot
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal Q.1.asIdeal Gal(K/B)]
  exact dedekindRamification_inertia_card_eq_ramificationIdxIn
    v.asIdeal P.1.asIdeal Gal(K/B) v.ne_bot

theorem decomposition (P Q : PrimeFiber B K v) :
    Nat.card (MulAction.stabilizer Gal(K/B) P.1.asIdeal) =
      Q.1.asIdeal.ramificationIdx (𝓞 B) * Q.1.asIdeal.inertiaDeg (𝓞 B) := by
  have := primeFiber_liesOver B K v P
  have := primeFiber_liesOver B K v Q
  have := P.1.isPrime
  have := Q.1.isPrime
  have : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  have : Q.1.asIdeal.IsMaximal := Q.1.isPrime.isMaximal Q.1.ne_bot
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal Q.1.asIdeal Gal(K/B),
    ← Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal Q.1.asIdeal Gal(K/B)]
  exact dedekindRamification_decomposition_card_eq_ramificationIdxIn_mul_inertiaDegIn
    v.asIdeal v.ne_bot P.1.asIdeal Gal(K/B)

namespace Comparison
variable {R U : Type} [CommRing R] [IsLocalRing R] [Group U]
  {p : Place K} (c : Comparison B p R U)

theorem inertia_iff (σ : U) : c.f σ ∈ p.asIdeal.inertia Gal(K/B) ↔
    ∀ x, c.action σ x - x ∈ maximalIdeal R := by
  rw [Ideal.mem_inertia]
  constructor
  · intro h x
    obtain ⟨y,hy⟩ := c.dense x 1
    rw [pow_one] at hy
    have hz := (c.mem _).mpr (h y)
    rw [map_sub,c.compatible] at hz
    have he : c.action σ (c.j y - x) ∈ maximalIdeal R := by
      intro hu
      exact hy (by simpa using (show IsUnit (c.action σ (c.j y - x)) from hu).map (c.action σ).symm)
    rw [map_sub] at he
    convert (maximalIdeal R).sub_mem ((maximalIdeal R).add_mem hz hy) he using 1
    abel
  · intro h y
    rw [← c.mem,map_sub,c.compatible]
    exact h _

theorem inertia_map (I : Subgroup U)
    (hi : ∀ σ, σ ∈ I ↔ ∀ x, c.action σ x - x ∈ maximalIdeal R) :
    I.map c.f = p.asIdeal.inertia Gal(K/B) := by
  apply le_antisymm
  · rintro _ ⟨σ,hσ,rfl⟩
    exact (c.inertia_iff _).mpr ((hi _).mp hσ)
  · intro g hg
    obtain ⟨σ,rfl⟩ := c.cover g (Ideal.inertia_le_stabilizer (M := Gal(K/B)) p.asIdeal hg)
    exact ⟨σ,(hi σ).mpr ((c.inertia_iff _).mp hg),rfl⟩

end Comparison
end UnitDistance.MixedTower.Layers
