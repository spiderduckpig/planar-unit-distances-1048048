module

public import UnitDistance.BinaryTower.Shift
public import UnitDistance.TsfasmanVladutPrimeRegroup

@[expose] public section

/-!
# Charging only the split places

The finite sum of prime terms includes inert primes. In a quadratic
extension a singleton fiber can afford one additional copy of its
own Euler term out of the two copies of the base term. Consequently
the relative residue argument requires only the split primes, even
when the number of small inert primes is proportional to the degree.
-/
namespace UnitDistance.BinaryTower.Debit
open NumberField IsDedekindDomain NumberFieldAnalysis Increment
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

def short (s : ℝ) (q : ℕ) := if q ≤ 2890000 then primeEulerLog q s else 0

theorem short_bounds {s : ℝ} (hs : 0 < s) {q : ℕ} (hq : 1 < q) :
    0 ≤ short s q ∧ short s q ≤ primeEulerLog q s := by
  unfold short
  split <;> exact ⟨by first | exact le_rfl | exact primeEulerLog_nonneg hq hs,
    by first | exact le_rfl | exact primeEulerLog_nonneg hq hs⟩

abbrev Prime (K : Type) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)

def norm {K : Type} [Field K] [NumberField K] (P : Prime K) := Ideal.absNorm P.asIdeal

variable (K : Type) [Field K] [NumberField K]

theorem short_sum {s : ℝ} (hs : 1 < s) :
    HasSum (fun P : Prime K => short s (norm P)) (debit K s * deg K) := by
  have ha : Summable (fun P : Prime K => short s (norm P)) :=
    (dedekindZeta_log_hasSum K hs).summable.of_nonneg_of_le
      (fun P => (short_bounds (zero_lt_one.trans hs) (primeIdeal_absNorm_gt_one K P)).1)
      (fun P => (short_bounds (zero_lt_one.trans hs) (primeIdeal_absNorm_gt_one K P)).2)
  have ht := tv_primeNormCount_hasSum_shift K (weight := short s) ha.hasSum
  have he := ht.tsum_eq
  rw [tsum_eq_sum (s:=small) (fun q hq => by
    rw [mem_small] at hq
    rw [short,ite_eq_right hq,mul_zero])] at he
  convert ha.hasSum using 1
  rw [← he,debit,finiteDebit,Finset.sum_mul]
  refine Finset.sum_congr rfl (fun q hq => ?_)
  rw [short,ite_eq_left (mem_small.mp hq),normalizedPrimeNormCount]
  have hd := degree_pos K
  unfold deg at *
  field_simp

variable (F : Type) [Field F] [NumberField F] [Algebra F K]

def Covers (J : Finset (Prime K)) : Prop :=
  ∀ P : Prime K, norm P ≤ 2890000 →
    2 ≤ Fintype.card (PrimeFiber F K (P.under (𝓞 F))) → P ∈ J

def selected (J : Finset (Prime K)) (s : ℝ) (P : Prime K) :=
  if P ∈ J then short s (norm P) else 0

theorem fiber_le (hq : Module.finrank F K = 2) {J : Finset (Prime K)} (hJ : Covers K F J)
    {s : ℝ} (hs : 0 < s) (p : Prime F) :
    (∑ P : PrimeFiber F K p, (primeEulerLog (norm P.1) s + short s (norm P.1) -
      selected K J s P.1)) ≤ 2*primeEulerLog (norm p) s := by
  have hn := primeEulerLog_nonneg (primeIdeal_absNorm_gt_one F p) hs
  by_cases hm : 2 ≤ Fintype.card (PrimeFiber F K p)
  · have he (P : PrimeFiber F K p) : selected K J s P.1 = short s (norm P.1) := by
      by_cases hh : norm P.1 ≤ 2890000
      · exact ite_eq_left (hJ _ hh (by rw [P.2]; exact hm))
      · simp [selected,short,hh]
    simp only [he,add_sub_cancel_right]
    have hh := primeFiber_log_sum_le F K p hs
    rw [hq,Nat.cast_ofNat] at hh
    exact hh
  calc
    _ ≤ ∑ _P : PrimeFiber F K p, 2*primeEulerLog (norm p) s := by
      refine Finset.sum_le_sum (fun P _ => ?_)
      have hb := short_bounds hs (primeIdeal_absNorm_gt_one K P.1)
      have ha := primeEulerLog_antitone (primeIdeal_absNorm_gt_one F p)
        (primeFiber_norm_le F K p P) hs
      unfold selected norm
      split <;> linarith only [ha,hb.2,hn]
    _ = (Fintype.card (PrimeFiber F K p) : ℝ) * (2*primeEulerLog (norm p) s) := by simp
    _ ≤ _ := mul_le_of_le_one_left (mul_nonneg (by norm_num) hn)
      (by exact_mod_cast (by omega : Fintype.card (PrimeFiber F K p) ≤ 1))

theorem euler (hq : Module.finrank F K = 2) {J : Finset (Prime K)} (hJ : Covers K F J)
    {s : ℝ} (hs : 1 < s) :
    Real.log (dedekindZeta K s).re + debit K s * deg K -
      ∑ P ∈ J, short s (norm P) ≤ 2*Real.log (dedekindZeta F s).re := by
  have hsel : HasSum (selected K J s) (∑ P ∈ J, short s (norm P)) := by
    convert hasSum_sum_of_ne_finset_zero (f:=selected K J s) (s:=J)
      (fun P hp => by simp [selected,hp]) using 1
    exact Finset.sum_congr rfl (fun P hp => (ite_eq_left hp).symm)
    infer_instance
  have hk := (((dedekindZeta_log_hasSum K hs).add (short_sum K hs)).sub hsel).tsum_fiberwise
    (HeightOneSpectrum.under (𝓞 F))
  exact hasSum_le (fun p => by
    change (∑' P : PrimeFiber F K p, (primeEulerLog (norm P.1) s + short s (norm P.1) -
      selected K J s P.1)) ≤ _
    rw [tsum_fintype]
    exact fiber_le K F hq hJ (zero_lt_one.trans hs) p) hk ((dedekindZeta_log_hasSum F hs).mul_left 2)

end
end UnitDistance.BinaryTower.Debit
