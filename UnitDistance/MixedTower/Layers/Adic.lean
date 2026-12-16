module

public import UnitDistance.MixedTower.Layers.Approx
public import UnitDistance.SIntegerCRTApproximation

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
open NumberField IsDedekindDomain UnitDistance.NumberFieldAnalysis
open scoped Classical
namespace UnitDistance.MixedTower.Layers

variable {B K : Type} [Field B] [NumberField B] [Field K] [NumberField K] [Algebra B K]

open IsLocalRing
open HeightOneSpectrum

section
variable (v : Place K)
local notation "O" => v.adicCompletionIntegers K

theorem adic_mem (x : 𝓞 K) :
    algebraMap (𝓞 K) O x ∈ maximalIdeal O ↔ x ∈ v.asIdeal := by
  change ¬ IsUnit (algebraMap (𝓞 K) O x) ↔ _
  rw [adicCompletionIntegers.isUnit_iff_valued_eq_one]
  change Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) x) ≠ 1 ↔ _
  rw [SIntegerCRT.valued_integer,← v.intValuation_lt_one_iff_mem]
  exact ⟨(v.intValuation_le_one x).lt_of_ne,ne_of_lt⟩

theorem adic_dense (a : O) (n : ℕ) :
    ∃ x : 𝓞 K, algebraMap (𝓞 K) O x - a ∈ maximalIdeal O ^ n := by
  obtain ⟨π,hπ⟩ := v.intValuation_exists_uniformizer
  have hmem : algebraMap (𝓞 K) O π ∈ maximalIdeal O := by
    rw [adic_mem,← v.intValuation_lt_one_iff_mem,hπ,← WithZero.exp_zero,WithZero.exp_lt_exp]
    norm_num
  obtain ⟨x,hx⟩ := SIntegerCRT.exists_integer_approximation v a a.property n
  refine ⟨x,?_⟩
  have hle : Ideal.span {algebraMap (𝓞 K) O (π ^ n)} ≤ maximalIdeal O ^ n := by
    rw [map_pow,Ideal.span_singleton_le_iff_mem]
    exact Ideal.pow_mem_pow hmem n
  apply hle
  rw [← SetLike.mem_coe,
    (adicCompletionIntegers.integers K v).coe_span_singleton_eq_setOfPred_le_v_algebraMap]
  change Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) x - a.1) ≤
    Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) (π ^ n))
  rw [SIntegerCRT.valued_integer,map_pow,hπ,← WithZero.exp_nsmul,nsmul_eq_mul,mul_neg_one]
  exact hx.le

end

section
variable {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]

theorem map_maximal (e : R ≃+* S) (x : R) :
    e x ∈ maximalIdeal S ↔ x ∈ maximalIdeal R := by
  change ¬ IsUnit (e x) ↔ ¬ IsUnit x
  exact not_congr ⟨fun hu => by simpa using hu.map e.symm,fun hu => hu.map e⟩

theorem map_power (e : R ≃+* S) {x : R} {n : ℕ} (hx : x ∈ maximalIdeal R ^ n) :
    e x ∈ maximalIdeal S ^ n := by
  have hle : maximalIdeal R ≤ (maximalIdeal S).comap e := fun y hy => (map_maximal e y).mpr hy
  exact Ideal.le_comap_pow _ n (pow_le_pow_left' hle n hx)

def ofGlobal {v : Place K} (e : R ≃+* v.adicCompletionIntegers K) : 𝓞 K →+* R :=
  e.symm.toRingHom.comp (algebraMap (𝓞 K) (v.adicCompletionIntegers K))

theorem ofGlobal_mem {v : Place K} (e : R ≃+* v.adicCompletionIntegers K) (x : 𝓞 K) :
    ofGlobal e x ∈ maximalIdeal R ↔ x ∈ v.asIdeal :=
  (map_maximal e.symm _).trans (adic_mem v x)

theorem ofGlobal_dense {v : Place K} (e : R ≃+* v.adicCompletionIntegers K) (a : R) (n : ℕ) :
    ∃ x : 𝓞 K, ofGlobal e x - a ∈ maximalIdeal R ^ n := by
  obtain ⟨x,hx⟩ := adic_dense v (e a) n
  refine ⟨x,?_⟩
  have h := map_power e.symm hx
  rw [map_sub,e.symm_apply_apply] at h
  exact h

end
end UnitDistance.MixedTower.Layers
