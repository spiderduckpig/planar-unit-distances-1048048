module

public import UnitDistance.MixedTower.Detector.Exceptional
public import UnitDistance.Octic.Critical.Tail

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

/-!
# Paying for every possible exceptional norm

The elementary and dihedral sieve leaves three prime candidates.
The square test leaves twenty-one other candidates. Even assigning
a normalized count of one to every entry costs less than one part
in a billion. The index in the zeta series is the norm minus two.
-/

noncomputable section
namespace UnitDistance.MixedTower.Analytic
open NumberFieldAnalysis Octic.Critical Detector

private theorem price :
    (∑ q ∈ exceptionIndices, (1:ℝ) / ((q:ℝ)+1)) ≤ 1/1000000000 := by
  have hx : (∑ q ∈ exceptionIndices, (1:ℚ) / ((q:ℚ)+1)) ≤ 1/1000000000 := by
    decide +kernel
  have h := (Rat.cast_le (K := ℝ)).mpr hx
  push_cast at h
  exact h

theorem exception_price {beta : ℕ → ℝ} (hb : ∀ q, beta q ∈ Set.Icc (0:ℝ) 1)
    {s : ℝ} (hs : 1 ≤ s) :
    (∑ q ∈ exceptionIndices, beta q * primeEulerLog (q+2) s) ≤ 1/1000000000 := by
  refine le_trans (Finset.sum_le_sum ?_) price
  intro q _
  have hg : 0 ≤ primeEulerLog (q+2) s :=
    primeEulerLog_nonneg (by omega) (zero_lt_one.trans_le hs)
  refine le_trans (mul_le_of_le_one_left hg (hb q).2) ?_
  have h := euler_upper (by omega : 1 < q+2) hs
  push_cast at h
  convert h using 1
  ring_nf

private theorem compare {A B : ℕ → ℝ} (S : Finset ℕ)
    (ha : Summable A) (hb : Summable B)
    (h : ∀ q, q ∉ S → A q ≤ B q / 9950000) :
    (∑' q, A q) - ∑ q ∈ S, A q ≤ ((∑' q, B q) - ∑ q ∈ S, B q) / 9950000 := by
  rw [← ha.sum_add_tsum_subtype_compl S, ← hb.sum_add_tsum_subtype_compl S,
    add_sub_cancel_left, add_sub_cancel_left, ← tsum_div_const]
  exact Summable.tsum_le_tsum (fun q => h q.1 q.2) (ha.subtype _)
    ((hb.subtype _).div_const _)

theorem compare_with_exceptions {A B : ℕ → ℝ} (S : Finset ℕ)
    (ha : Summable A) (hb : Summable B)
    (h₁ : ∀ q, 0 ≤ A q) (h₂ : ∀ q, 0 ≤ B q)
    (he : (∑ q ∈ exceptionIndices, A q) ≤ 1/1000000000)
    (h : ∀ q, q ∉ S → q ∉ exceptionIndices → A q ≤ B q / 9950000) :
    (∑' q, A q) - ∑ q ∈ S, A q ≤
      ((∑' q, B q) - ∑ q ∈ S, B q) / 9950000 + 1/1000000000 := by
  have hc := compare (S ∪ exceptionIndices) ha hb (by
    intro q hq
    simp only [Finset.mem_union,not_or] at hq
    exact h q hq.1 hq.2)
  have hx : 0 ≤ ∑ q ∈ S ∩ exceptionIndices, A q := Finset.sum_nonneg fun q _ => h₁ q
  have hy : (∑ q ∈ S, B q) ≤ ∑ q ∈ S ∪ exceptionIndices, B q :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun q _ _ => h₂ q
  linarith only [hc,hx,hy,he,Finset.sum_union_inter (s₁ := S) (s₂ := exceptionIndices) (f := A)]

end UnitDistance.MixedTower.Analytic
