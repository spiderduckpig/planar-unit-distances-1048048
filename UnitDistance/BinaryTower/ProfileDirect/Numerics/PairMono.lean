-- Specialized from UnitDistance.MixedTower.Numerics.PairMono (see lean/NOTICE).
-- Adapted from UnitDistance.PairMassCellCertificate (see lean/NOTICE).
module

public import UnitDistance.PairMassCellCertificate
public import UnitDistance.PairBinomialTail
public import UnitDistance.BinaryTower.ProfileDirect.Geometry.StudentProfiles
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
set_option backward.privateInPublic true


noncomputable section
open scoped BigOperators
open MeasureTheory Set

namespace UnitDistance.BinaryTower.ProfileDirect.Witness

abbrev bernstein2 := _root_.UnitDistance.Witness.bernstein2

def bernsteinDerivativeCoefficients (i : Fin 3) (j : Fin 4) : ℚ :=
  bernsteinCoefficients i.succ j - bernsteinCoefficients i.castSucc j

def polynomialDerivFirst (t u : ℝ) : ℝ :=
  3 * ∑ i : Fin 3, ∑ j : Fin 4,
    (bernsteinDerivativeCoefficients i j : ℝ) *
      bernstein2 i t * bernstein3 j u

theorem bernstein3_hasDerivAt (i : Fin 4) (t : ℝ) :
    HasDerivAt (bernstein3 i) (3 *
      ((if h : (i : ℕ) = 0 then 0 else bernstein2 ⟨(i : ℕ) - 1, by omega⟩ t) -
       (if h : (i : ℕ) = 3 then 0 else bernstein2 ⟨(i : ℕ), by omega⟩ t))) t := by
  exact _root_.UnitDistance.Witness.bernstein3_hasDerivAt i t

theorem polynomial_hasDerivAt_first (t u : ℝ) :
    HasDerivAt (fun x => polynomial x u) (polynomialDerivFirst t u) t := by
  unfold polynomial
  have h : HasDerivAt
      (fun x => ∑ i : Fin 4, ∑ j : Fin 4,
        (bernsteinCoefficients i j : ℝ) * bernstein3 i x * bernstein3 j u)
      (∑ i : Fin 4, ∑ j : Fin 4,
        (bernsteinCoefficients i j : ℝ) *
          (3 * ((if h : (i : ℕ) = 0 then 0 else
            bernstein2 ⟨(i : ℕ) - 1, by omega⟩ t) -
           (if h : (i : ℕ) = 3 then 0 else
            bernstein2 ⟨(i : ℕ), by omega⟩ t))) * bernstein3 j u) t := by
    apply HasDerivAt.fun_sum
    intro i hi
    apply HasDerivAt.fun_sum
    intro j hj
    exact ((bernstein3_hasDerivAt i t).const_mul
      (bernsteinCoefficients i j : ℝ)).mul_const (bernstein3 j u)
  convert h using 1
  norm_num [polynomialDerivFirst, bernstein2, _root_.UnitDistance.Witness.bernstein2, bernstein3,
    bernsteinDerivativeCoefficients, bernsteinCoefficients, Fin.sum_univ_succ, Nat.choose]
  ring

theorem bernstein2_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (i : Fin 3) :
    0 ≤ bernstein2 i t := by
  exact _root_.UnitDistance.Witness.bernstein2_nonneg ht0 ht1 i

theorem polynomialDerivFirst_nonneg {t u : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 0 ≤ polynomialDerivFirst t u := by
  unfold polynomialDerivFirst
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro j hj
  have hc : (0 : ℝ) ≤ (bernsteinDerivativeCoefficients i j : ℝ) := by
    fin_cases i <;> fin_cases j <;> norm_num [bernsteinDerivativeCoefficients, bernsteinCoefficients]
  exact mul_nonneg (mul_nonneg hc (bernstein2_nonneg ht0 ht1 i))
    (bernstein3_nonneg hu0 hu1 j)

theorem polynomial_monotone_first {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    MonotoneOn (fun t => polynomial t u) (Icc (0 : ℝ) 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · unfold polynomial bernstein3
    fun_prop
  · unfold polynomial bernstein3
    fun_prop
  · intro t ht
    rw [(polynomial_hasDerivAt_first t u).deriv]
    have ht' : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
    exact polynomialDerivFirst_nonneg ht'.1 ht'.2 hu0 hu1

theorem polynomial_comm (t u : ℝ) : polynomial t u = polynomial u t := by
  norm_num [polynomial, bernstein3, bernsteinCoefficients, Fin.sum_univ_succ, Nat.choose]
  ring

theorem polynomial_monotone_second {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    MonotoneOn (fun u => polynomial t u) (Icc (0 : ℝ) 1) := by
  intro u hu v hv huv
  change polynomial t u ≤ polynomial t v
  rw [polynomial_comm t u, polynomial_comm t v]
  exact polynomial_monotone_first ht0 ht1 hu hv huv

theorem polynomial_cell_bounds {l r b top x y : ℝ}
    (hl : 0 ≤ l) (hlx : l ≤ x) (hxr : x ≤ r) (hr : r ≤ 1)
    (hb : 0 ≤ b) (hby : b ≤ y) (hyt : y ≤ top) (htop : top ≤ 1) :
    polynomial l b ≤ polynomial x y ∧ polynomial x y ≤ polynomial r top := by
  have hl1 : l ≤ 1 := (hlx.trans hxr).trans hr
  have hx0 : 0 ≤ x := hl.trans hlx
  have hx1 : x ≤ 1 := hxr.trans hr
  have hr0 : 0 ≤ r := hl.trans (hlx.trans hxr)
  have hy0 : 0 ≤ y := hb.trans hby
  have hy1 : y ≤ 1 := hyt.trans htop
  have ht0 : 0 ≤ top := hb.trans (hby.trans hyt)
  constructor
  · exact (polynomial_monotone_second hl hl1 ⟨hb, hby.trans hy1⟩ ⟨hy0, hy1⟩ hby).trans
      (polynomial_monotone_first hy0 hy1 ⟨hl, hl1⟩ ⟨hx0, hx1⟩ hlx)
  · exact (polynomial_monotone_first hy0 hy1 ⟨hx0, hx1⟩ ⟨hr0, hr⟩ hxr).trans
      (polynomial_monotone_second hr0 hr ⟨hy0, hy1⟩ ⟨ht0, htop⟩ hyt)

end UnitDistance.BinaryTower.ProfileDirect.Witness
