module

public import UnitDistance.BinaryTower.MarkStageUpper
public import UnitDistance.RelativeEuler

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

/-! A local nondivisibility certificate and a bound on Hilbert's sum
give the required integral inequality for every factor of the global different. -/

noncomputable section
open NumberField IsDedekindDomain UnitDistance.NumberFieldAnalysis
open scoped Classical NumberField
namespace UnitDistance.BinaryTower.ProfileDirect.MarkStage

open ClassFieldTower.Sawin UniqueFactorizationMonoid

theorem scale_bound {a b d e : ℕ} (hb : 0 < b)
    (h : (d : ℝ) ≤ e * ((a : ℝ) / b - 1 + 1)) : b * d ≤ a * e := by
  have hd : (0 : ℝ) < b := by exact_mod_cast hb
  rw [sub_add_cancel, ← mul_div_assoc, le_div_iff₀ hd, mul_comm (d : ℝ),
    mul_comm (e : ℝ)] at h
  exact_mod_cast h

variable {B K : Type} [Field B] [NumberField B] [Field K] [NumberField K]
    [Algebra B K]

local notation "D" => differentIdeal (𝓞 B) (𝓞 K)

theorem order_le (P : HeightOneSpectrum (𝓞 K)) (d : ℕ)
    (h : ¬ P.asIdeal ^ (d + 1) ∣ D) :
    (normalizedFactors D).count P.asIdeal ≤ d := by
  have : P.asIdeal.IsMaximal := P.isPrime.isMaximal P.ne_bot
  obtain ⟨J, _, hJ⟩ := Ideal.eq_prime_pow_mul_coprime
    (show D ≠ ⊥ from differentIdeal_ne_bot) P.asIdeal
  by_contra! hlt
  exact h ((pow_dvd_pow P.asIdeal (Nat.succ_le_of_lt hlt)).trans ⟨J, hJ⟩)

theorem on_support {ι : Type} (v : ι → HeightOneSpectrum (𝓞 B))
    (hu : IsUnramifiedAtFinitePlacesOutside B K (Set.range v))
    (q : ι → Ideal (𝓞 K) → Prop)
    (hf : ∀ i, ∀ P : PrimeFiber B K (v i), q i P.1.asIdeal) :
    ∀ P ∈ normalizedFactors D, ∃ i, P.LiesOver (v i).asIdeal ∧ q i P := by
  intro P hp
  have hP := prime_of_normalized_factor P hp
  have hP' := Ideal.isPrime_of_prime hP
  let p : HeightOneSpectrum (𝓞 K) := ⟨P, hP', hP.ne_zero⟩
  have hv : p.under (𝓞 B) ∈ Set.range v := by
    by_contra hn
    have hh : Algebra.IsUnramifiedAt (𝓞 B) P := hu p hn
    exact (not_dvd_differentIdeal_iff.mpr hh) (dvd_of_mem_normalizedFactors hp)
  obtain ⟨i, hi⟩ := hv
  let Q : PrimeFiber B K (v i) := ⟨p, hi.symm⟩
  exact ⟨i, primeFiber_liesOver B K (v i) Q, hf i Q⟩

end UnitDistance.BinaryTower.ProfileDirect.MarkStage
