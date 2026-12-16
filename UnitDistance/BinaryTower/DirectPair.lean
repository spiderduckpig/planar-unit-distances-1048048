module

public import UnitDistance.BinaryTower.DirectPlane
public import UnitDistance.BinaryTower.DirectEuler
public import UnitDistance.BinaryTower.DirectDebit

@[expose] public section

/-! Exact comparison with the finite set of conjugate prime pairs used
in the geometric construction. -/
namespace UnitDistance.BinaryTower.ProfileDirect
open NumberField NumberFieldAnalysis RelativeIdealCosets DirectDebit Increment
open Debit (zetaRate rel)
open scoped Classical
set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2400000
noncomputable section

variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] [Algebra.IsQuadraticExtension F K]
  {S : Type*} [Fintype S] {ι : K ≃ₐ[F] K}

def primes (D : PrimePairFamily ι S) := Finset.univ.image D.prime

theorem selected_cost (D : PrimePairFamily ι S) (v : S → Place)
    (hQ : ∀ i, (Ideal.absNorm (D.prime (i,false)).asIdeal:ℝ) = Witness.residueCard (v i))
    {s : ℝ} (hs : 1 < s) :
    (∑ P ∈ primes D, short s (DirectDebit.norm P)) ≤ -2*∑ i, loss (v i) := by
  have hi : Function.Injective D.prime := fun _ _ h => D.distinct (congrArg _ h)
  rw [primes,Finset.sum_image hi.injOn,Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [Fintype.sum_bool,DirectDebit.norm,DirectDebit.norm,D.partner,conjugateIdeal_absNorm]
  have hp := primeIdeal_absNorm_gt_one K (D.prime (i,false))
  let q := Ideal.absNorm (D.prime (i,false)).asIdeal
  rw [loss]
  split
  · have he := (short_bounds (zero_lt_one.trans hs) hp).2.trans
      (primeEulerLog_antitone_exponent hp zero_lt_one hs.le)
    rw [primeEulerLog,Real.rpow_neg_one,hQ] at he
    rw [one_div]
    linarith only [he]
  · rename_i h
    have hl : 1690000 < (q : ℝ) := by rw [show (q:ℝ) = _ from hQ i]; exact lt_of_not_ge h
    have he := short_large (s := s) (show 1690000 < q by exact_mod_cast hl)
    unfold q at he
    rw [hQ] at he
    linarith only [he]

theorem pair_debit (D : PrimePairFamily ι S) (v : S → Place)
    (hQ : ∀ i, (Ideal.absNorm (D.prime (i,false)).asIdeal:ℝ) = Witness.residueCard (v i))
    (hJ : Covers K F (primes D))
    {s : ℝ} (hs : 1 < s) :
    2*zetaRate K s - zetaRate F s + (∑ i, loss (v i))/deg F ≤ zetaRate K s - debit K s := by
  have hq := Algebra.IsQuadraticExtension.finrank_eq_two F K
  have hm := euler K F hq hJ hs
  have hp := selected_cost D v hQ hs
  have h := degree_pos F
  change 2*(Real.log (dedekindZeta K s).re / deg K) - Real.log (dedekindZeta F s).re / deg F +
    _ ≤ Real.log (dedekindZeta K s).re / deg K - _
  rw [degree_two K F hq] at hm ⊢
  field_simp
  linarith only [hm,hp]

theorem residue_bound (D : PrimePairFamily ι S) (v : S → Place)
    (hQ : ∀ i, (Ideal.absNorm (D.prime (i,false)).asIdeal:ℝ) = Witness.residueCard (v i))
    (hJ : Covers K F (primes D)) {s : ℝ} (hs : 1 < s)
    (hrel : rel K F ≤ 2*zetaRate K s - zetaRate F s + 1/100000000)
    (hζ : zetaRate K s < debit K s + 137/100000000) :
    ResidueBound F K v := by
  have he := pair_debit D v hQ hJ hs
  unfold ResidueBound
  apply (div_le_iff₀ (degree_pos F)).mp
  rw [add_div]
  change rel K F + _ ≤ _
  unfold error
  linarith only [he,hrel,hζ,DirectDebit.tail_direct.2]

end
end UnitDistance.BinaryTower.ProfileDirect
