module

public import UnitDistance.MixedTower.Base.Places
public import UnitDistance.MixedTower.Relations.Odd
public import UnitDistance.Sqrt241.Generators.Kummer
public import UnitDistance.Sqrt241.Relation.SqrtCharacter
public import UnitDistance.Upstream.Yamaguchi.SawinTotallyRealTowers.UnramifiedProPRelationRank.Local.FinitePlaceInertiaFixedUnramified
import Mathlib.Tactic.NormNum

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 2000000

/-!
# Quadratic characters ramified at one prescribed prime away from S

Principalize that prime after inverting 30. An inertia-fixed square
root at the chosen prime would have even valuation there.
-/

noncomputable section
open NumberField IsDedekindDomain
open scoped NumberField WithZero
open ClassFieldTower.Martinet.Shafarevich ClassFieldTower.Sawin
open UnitDistance.Sqrt241.Relation UnitDistance.Sqrt241.Tower
open AlgebraicNumberTheory.Valuations

namespace UnitDistance.MixedTower.Relations

variable (B : Type) [Field B] [NumberField B]

def Principal : Prop :=
  ∀ I : Ideal (𝓞 B), I ≠ ⊥ →
    ∃ (a : 𝓞 B) (J : Ideal (𝓞 B)) (k : ℕ), a ≠ 0 ∧ (30 : 𝓞 B)^k ∈ J ∧
      I * J = Ideal.span {a}

theorem outside_two {v : HeightOneSpectrum (𝓞 B)} (hv : v ∉ Base.S B) :
    (2 : 𝓞 B) ∉ v.asIdeal := by
  intro h
  apply hv
  change (30 : 𝓞 B) ∈ v.asIdeal
  rw [show (30 : 𝓞 B) = 15 * 2 by norm_num]
  exact v.asIdeal.mul_mem_left _ h

theorem uniformizer (v : HeightOneSpectrum (𝓞 B)) (hv : v ∉ Base.S B)
    (hp : Principal B) :
    ∃ a : 𝓞 B, v.valuation B (a : B) = WithZero.exp (-1 : ℤ) ∧
      ∀ w : HeightOneSpectrum (𝓞 B), w ∉ Base.S B → w ≠ v → a ∉ w.asIdeal := by
  obtain ⟨a,J,k,ha,hk,hJ⟩ := hp _ v.ne_bot
  have h (w : HeightOneSpectrum (𝓞 B)) (hw : w ∉ Base.S B) : ¬ J ≤ w.asIdeal := by
    intro hle
    exact hw (w.isPrime.mem_of_pow_mem k (hle hk))
  refine ⟨a,?_,?_⟩
  · have hne : v.asIdeal * J ≠ 0 := by
      rw [hJ]
      exact Submodule.span_singleton_eq_bot.mp.mt ha
    have hmul := multiplicity_mul v.prime (FiniteMultiplicity.of_prime_left v.prime hne)
    have h1 := multiplicity_self (FiniteMultiplicity.of_prime_left v.prime v.ne_bot)
    have h0 : multiplicity v.asIdeal J = 0 :=
      multiplicity_eq_zero_of_not_dvd (fun hd => h v hv (Ideal.dvd_iff_le.mp hd))
    rw [v.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity ha,
      ← hJ, hmul, h1, h0]
    simp
  · intro w hw hne hmem
    have hle : Ideal.span {a} ≤ w.asIdeal := by rw [Ideal.span_singleton_le_iff_mem]; exact hmem
    rw [← hJ] at hle
    rcases w.isPrime.mul_le.mp hle with h'|h'
    · exact hne (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top h').symm)
    · exact h w hw h'

theorem ramified (a : B) (ha : ¬ IsSquare a)
    (v : HeightOneSpectrum (𝓞 B)) (hv : v.valuation B a = WithZero.exp (-1 : ℤ)) :
    ¬ ∀ σ : finitePlaceAbsoluteInertiaSubgroup B v,
      sqrtCharacter a ha (finitePlaceAbsoluteDecompositionInclusion B v σ.1) = 1 := by
  intro h
  let E := (sqrtField a ha).toIntermediateField
  have : IsGalois B E := (sqrtField a ha).isGalois
  have : NumberField E := NumberField.of_module_finite B E
  have hu := chosenFinitePlaceIsUnramified_of_absoluteInertiaFixes B E v (by
    intro σ x
    have he := (quadraticAbsoluteCharacter_eq_one_iff B (sqrtField a ha)
      (sqrtField_finrank a ha) _).mp (h σ)
    have he' := AlgEquiv.restrictNormal_commutes
      (σ.1.1 : Gal(AlgebraicClosure B/B)) E x
    change (AlgEquiv.restrictNormalHom (F := B) (K₁ := AlgebraicClosure B) E σ.1.1) = 1 at he
    change (σ.1.1 : Gal(AlgebraicClosure B/B)).restrictNormal E = 1 at he
    rw [he] at he'
    exact he'.symm)
  obtain ⟨w,hw⟩ := exists_heightOneSpectrum_liesOver (L := E) v
  have hb : finitePlaceBelow (K := B) w = v :=
    HeightOneSpectrum.ext (w.asIdeal.over_def v.asIdeal).symm
  have : Algebra.IsUnramifiedAt (𝓞 B) w.asIdeal :=
    isUnramifiedAt_at_finitePlaceAbove_of_chosenFinitePlaceIsUnramified v w hb hu
  obtain ⟨t,ht⟩ := isSquare_valuation_of_isUnramifiedAt v w a (sqrtGenerator a ha)
    (sqrtGenerator_sq a ha)
  rw [hv, ← sq] at ht
  have hn : t ≠ 0 := by
    intro hz
    exact WithZero.exp_ne_zero (ht.trans (by simp [hz]))
  exact odd (b := 1) hn (by simpa using ht.symm)

end UnitDistance.MixedTower.Relations
