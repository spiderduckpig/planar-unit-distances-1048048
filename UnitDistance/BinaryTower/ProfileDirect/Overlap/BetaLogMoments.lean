-- Specialized from UnitDistance.MixedTower.Overlap.BetaLogMoments (see lean/NOTICE).
-- Adapted from UnitDistance.PairOverlapBetaLogMoments (see lean/NOTICE).
module

public import UnitDistance.BinaryTower.ProfileDirect.Overlap.BetaDensity


@[expose] public section
set_option backward.privateInPublic true


/-! Exact logarithmic moments of the beta densities in the overlap. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology

namespace UnitDistance.BinaryTower.ProfileDirect.Witness

theorem integral_pairOverlapBetaDensity (i k : Fin 4) :
    (∫ t in Ioo (0 : ℝ) 1, pairOverlapBetaDensity i k t) = 1 := by
  have hα : 0 < s + (i : ℕ) / 2 := by positivity [witness_basic.1]
  have hβ : 0 < s + (k : ℕ) / 2 := by positivity [witness_basic.1]
  have heq : pairOverlapBetaDensity i k =
      fun t => pairOverlapBetaNormalization i k * realBetaWeight (s + (i : ℕ) / 2) (s + (k : ℕ) / 2) t := by
    funext t
    unfold pairOverlapBetaDensity realBetaWeight
    ring
  rw [heq, integral_const_mul, integral_realBetaWeight hα hβ]
  unfold pairOverlapBetaNormalization
  have cancel (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : x/y * (y/x) = 1 := by
    field_simp
  exact cancel _ _ (Real.Gamma_pos_of_pos (add_pos hα hβ))
    (mul_pos (Real.Gamma_pos_of_pos hα) (Real.Gamma_pos_of_pos hβ))

theorem integral_pairOverlapBetaDensity_mul_log (i k : Fin 4) :
    (∫ t in Ioo (0 : ℝ) 1, pairOverlapBetaDensity i k t * Real.log t) =
      (Complex.digamma ((s + (i : ℕ) / 2 : ℝ) : ℂ)).re -
        (Complex.digamma ((s + (i : ℕ) / 2 + (s + (k : ℕ) / 2) : ℝ) : ℂ)).re := by
  have hs : 1 < s := by norm_num [s]
  have hα : 1 < s + (i : ℕ) / 2 := by linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]
  have hβ : 1 < s + (k : ℕ) / 2 := by linarith [Nat.cast_nonneg (α := ℝ) (k : ℕ)]
  have heq : (fun t => pairOverlapBetaDensity i k t * Real.log t) =
      fun t => pairOverlapBetaNormalization i k *
        (realBetaWeight (s + (i : ℕ) / 2) (s + (k : ℕ) / 2) t * Real.log t) := by
    funext t
    unfold pairOverlapBetaDensity realBetaWeight
    ring
  rw [heq, integral_const_mul, integral_realBetaWeight_mul_log hα hβ.le]
  unfold pairOverlapBetaNormalization
  field_simp [ne_of_gt (Real.Gamma_pos_of_pos (by linarith : 0 < s + (i : ℕ) / 2)),
    ne_of_gt (Real.Gamma_pos_of_pos (by linarith : 0 < s + (k : ℕ) / 2)),
    ne_of_gt (Real.Gamma_pos_of_pos (by linarith : 0 < s + (i : ℕ) / 2 + (s + (k : ℕ) / 2)))]

theorem pairOverlapBetaDensity_one_sub (i k : Fin 4) (t : ℝ) :
    pairOverlapBetaDensity k i (1-t) = pairOverlapBetaDensity i k t := by
  unfold pairOverlapBetaDensity pairOverlapBetaNormalization
  rw [sub_sub_cancel]
  rw [add_comm (s + (k : ℕ) / 2) (s + (i : ℕ) / 2),
    mul_comm (Real.Gamma (s + (k : ℕ) / 2)) (Real.Gamma (s + (i : ℕ) / 2))]
  ring

theorem integral_pairOverlapBetaDensity_mul_log_one_sub (i k : Fin 4) :
    (∫ t in Ioo (0 : ℝ) 1, pairOverlapBetaDensity i k t * Real.log (1-t)) =
      (Complex.digamma ((s + (k : ℕ) / 2 : ℝ) : ℂ)).re -
        (Complex.digamma ((s + (i : ℕ) / 2 + (s + (k : ℕ) / 2) : ℝ) : ℂ)).re := by
  have hi := integral_Ioo_one_sub (fun t => pairOverlapBetaDensity k i t * Real.log t)
  simp only [pairOverlapBetaDensity_one_sub] at hi
  rw [hi, integral_pairOverlapBetaDensity_mul_log, add_comm (s + (k : ℕ) / 2) (s + (i : ℕ) / 2)]

theorem integrableOn_pairOverlapBetaDensity (i k : Fin 4) :
    IntegrableOn (pairOverlapBetaDensity i k) (Ioo (0 : ℝ) 1) := by
  have hs : 1 < s := by norm_num [s]
  have hα : 1 ≤ s + (i : ℕ) / 2 := by linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]
  have hβ : 1 ≤ s + (k : ℕ) / 2 := by linarith [Nat.cast_nonneg (α := ℝ) (k : ℕ)]
  apply ((integrableOn_realBetaWeight hα hβ).const_mul (pairOverlapBetaNormalization i k)).congr
  filter_upwards with t
  unfold realBetaWeight pairOverlapBetaDensity
  ring

theorem integrableOn_pairOverlapBetaDensity_mul_log (i k : Fin 4) :
    IntegrableOn (fun t => pairOverlapBetaDensity i k t * Real.log t) (Ioo (0 : ℝ) 1) := by
  have hs : 1 < s := by norm_num [s]
  have hα : 1 < s + (i : ℕ) / 2 := by linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]
  have hβ : 1 ≤ s + (k : ℕ) / 2 := by linarith [Nat.cast_nonneg (α := ℝ) (k : ℕ)]
  apply (((hasDerivAt_integral_realBetaWeight hα hβ).1).const_mul
    (pairOverlapBetaNormalization i k)).congr
  filter_upwards with t
  unfold realBetaWeight pairOverlapBetaDensity
  ring

theorem integrableOn_pairOverlapBetaDensity_mul_log_one_sub (i k : Fin 4) :
    IntegrableOn (fun t => pairOverlapBetaDensity i k t * Real.log (1-t)) (Ioo (0 : ℝ) 1) := by
  have hi := integrableOn_Ioo_one_sub (fun t => pairOverlapBetaDensity k i t * Real.log t)
    (integrableOn_pairOverlapBetaDensity_mul_log k i)
  simpa only [pairOverlapBetaDensity_one_sub] using hi

theorem integral_pairOverlapBetaDensity_mul_log_product (i k : Fin 4) :
    (∫ t in Ioo (0 : ℝ) 1, pairOverlapBetaDensity i k t * Real.log (t*(1-t))) =
      (Complex.digamma ((s + (i : ℕ) / 2 : ℝ) : ℂ)).re +
        (Complex.digamma ((s + (k : ℕ) / 2 : ℝ) : ℂ)).re -
          2 * (Complex.digamma ((s + (i : ℕ) / 2 + (s + (k : ℕ) / 2) : ℝ) : ℂ)).re := by
  have heq : (fun t => pairOverlapBetaDensity i k t * Real.log (t*(1-t))) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) 1)]
        (fun t => pairOverlapBetaDensity i k t * Real.log t +
          pairOverlapBetaDensity i k t * Real.log (1-t)) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
    rw [Real.log_mul ht.1.ne' (sub_pos.mpr ht.2).ne']
    ring
  rw [integral_congr_ae heq, integral_add (integrableOn_pairOverlapBetaDensity_mul_log i k)
    (integrableOn_pairOverlapBetaDensity_mul_log_one_sub i k),
    integral_pairOverlapBetaDensity_mul_log, integral_pairOverlapBetaDensity_mul_log_one_sub]
  ring

theorem integrableOn_pairOverlapBetaDensity_mul_log_product (i k : Fin 4) :
    IntegrableOn (fun t => pairOverlapBetaDensity i k t * Real.log (t*(1-t))) (Ioo (0 : ℝ) 1) := by
  apply ((integrableOn_pairOverlapBetaDensity_mul_log i k).add
    (integrableOn_pairOverlapBetaDensity_mul_log_one_sub i k)).congr
  filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
  rw [Real.log_mul ht.1.ne' (sub_pos.mpr ht.2).ne']
  simp only [Pi.add_apply]
  ring

end UnitDistance.BinaryTower.ProfileDirect.Witness
