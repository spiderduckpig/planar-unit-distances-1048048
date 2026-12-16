-- Specialized from UnitDistance.MixedTower.Overlap.Gram (see lean/NOTICE).
module

public import UnitDistance.BinaryTower.ProfileDirect.Overlap.RemainderSum

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-!
# Positivity of the mixed difference of radial autocorrelations

Reflection and translation express each loss of a one-coordinate
convolution as half the inner product of two translated differences.
After taking the product in the two coordinates, the signed coefficient
contraction becomes the integral of a square divided by four.
-/

noncomputable section
open MeasureTheory Set

namespace UnitDistance.BinaryTower.ProfileDirect.Witness.Overlap

def factor (i : Fin 4) (z : ℂ) := studentCoordinate z ^ (s + (i : ℕ) / 2)

def diff (i : Fin 4) (h z : ℂ) := factor i z - factor i (z+h)

def loss (i k : Fin 4) (h : ℂ) :=
  pairOverlapCoordinateConvolution i k 0 - pairOverlapCoordinateConvolution i k h

theorem factor_neg (i : Fin 4) (z : ℂ) : factor i (-z) = factor i z := by
  simp [factor,studentCoordinate]

theorem integrable_factors (i k : Fin 4) (h : ℂ) :
    Integrable (fun z => factor i z * factor k (z+h)) := by
  apply integrable_studentCoordinate_mul
  · have hs : 1 < s := by norm_num [s]
    linarith [Nat.cast_nonneg (α := ℝ) i.val]
  · positivity [witness_basic.1]

theorem integrable_diff (i k : Fin 4) (h : ℂ) :
    Integrable (fun z => diff i h z * diff k h z) := by
  have h₀ : Integrable (fun z => factor i z * factor k z) := by
    simpa using integrable_factors i k 0
  have h₁ : Integrable (fun z => factor i (z+h) * factor k z) := by
    simpa only [mul_comm] using integrable_factors k i h
  have h₂ := h₀.comp_add_right h
  simp only [diff,sub_mul,mul_sub]
  exact (h₀.sub h₁).sub ((integrable_factors i k h).sub h₂)

theorem integral_diff (i k : Fin 4) (h : ℂ) :
    (∫ z, diff i h z * diff k h z) = 2 * loss i k h := by
  have h₀ : Integrable (fun z => factor i z * factor k z) := by
    simpa using integrable_factors i k 0
  have h₁ : Integrable (fun z => factor i (z+h) * factor k z) := by
    simpa only [mul_comm] using integrable_factors k i h
  have h₂ := h₀.comp_add_right h
  have hsymm : (∫ z, factor i (z+h) * factor k z) =
      ∫ z, factor i z * factor k (z+h) := by
    rw [← integral_neg_eq_self (fun z => factor i (z+h) * factor k z) volume,
      ← integral_add_right_eq_self (fun z => factor i (-z+h) * factor k (-z)) h]
    simp only [show ∀ z : ℂ, -(z+h)+h = -z by intro z; abel,factor_neg]
  have he : (∫ z, factor i (z+h) * factor k (z+h)) = ∫ z, factor i z * factor k z :=
    integral_add_right_eq_self (fun z => factor i z * factor k z) h
  simp only [diff,sub_mul,mul_sub]
  have hu : Integrable (fun z => factor i z * factor k z - factor i (z+h) * factor k z) :=
    h₀.sub h₁
  have hv : Integrable (fun z => factor i z * factor k (z+h) - factor i (z+h) * factor k (z+h)) :=
    (integrable_factors i k h).sub h₂
  rw [integral_sub hu hv,integral_sub h₀ h₁,integral_sub (integrable_factors i k h) h₂,hsymm,he]
  simp only [loss,pairOverlapCoordinateConvolution,add_zero,factor]
  ring

theorem integral_four {X : Type} [MeasureSpace X] (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → X → ℝ)
    (hi : ∀ i j k l, Integrable (f i j k l)) :
    (∫ x, ∑ i, ∑ j, ∑ k, ∑ l, f i j k l x) = ∑ i, ∑ j, ∑ k, ∑ l, ∫ x, f i j k l x := by
  have h₁ (i j k : Fin 4) := integrable_finsetSum Finset.univ fun l _ => hi i j k l
  have h₂ (i j : Fin 4) := integrable_finsetSum Finset.univ fun k _ => h₁ i j k
  have h₃ (i : Fin 4) := integrable_finsetSum Finset.univ fun j _ => h₂ i j
  rw [integral_finsetSum _ fun i _ => h₃ i]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ fun j _ => h₂ i j]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finsetSum _ fun k _ => h₁ i j k]
  apply Finset.sum_congr rfl
  intro k _
  exact integral_finsetSum _ fun l _ => hi i j k l

def product (i j k l : Fin 4) (h r : ℂ) (z : ℂ × ℂ) : ℝ :=
  pairOverlapCoefficientProduct i j k l *
    ((diff i h z.1 * diff k h z.1) * (diff j r z.2 * diff l r z.2))

theorem integrable_product (i j k l : Fin 4) (h r : ℂ) :
    Integrable (product i j k l h r) :=
  ((integrable_diff i k h).mul_prod (integrable_diff j l r)).const_mul _

theorem integral_product (i j k l : Fin 4) (h r : ℂ) :
    (∫ z, product i j k l h r z) =
    4 * (pairOverlapCoefficientProduct i j k l * (loss i k h * loss j l r)) := by
  unfold product
  rw [integral_const_mul]
  have he := integral_prod_mul (μ := (volume : Measure ℂ)) (ν := (volume : Measure ℂ))
    (fun z => diff i h z * diff k h z) (fun z => diff j r z * diff l r z)
  rw [integral_diff,integral_diff] at he
  rw [show (volume : Measure (ℂ × ℂ)) = volume.prod volume by rfl,he]
  ring

theorem gram (h r : ℂ) : 0 ≤ ∑ i, ∑ j, ∑ k, ∑ l,
    pairOverlapCoefficientProduct i j k l * (loss i k h * loss j l r) := by
  have hn : 0 ≤ ∫ z, ∑ i, ∑ j, ∑ k, ∑ l, product i j k l h r z := by
    apply integral_nonneg
    intro z
    let F (i j : Fin 4) := (pairOverlapPowerCoefficient i j : ℝ) * diff i h z.1 * diff j r z.2
    have he : (∑ i, ∑ j, ∑ k, ∑ l, product i j k l h r z) = (∑ i, ∑ j, F i j)^2 := by
      rw [sq,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      unfold product pairOverlapCoefficientProduct F
      ring
    change 0 ≤ ∑ i, ∑ j, ∑ k, ∑ l, product i j k l h r z
    rw [he]
    exact sq_nonneg _
  rw [integral_four (fun i j k l => product i j k l h r)
    (fun i j k l => integrable_product i j k l h r)] at hn
  simp_rw [integral_product,← Finset.mul_sum] at hn
  linarith

end UnitDistance.BinaryTower.ProfileDirect.Witness.Overlap
