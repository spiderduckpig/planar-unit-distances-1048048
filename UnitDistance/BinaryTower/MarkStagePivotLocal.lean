module

public import UnitDistance.BinaryTower.RootBreak
public import UnitDistance.BinaryTower.TransportQuadratic
public import UnitDistance.MixedTower.Local.UpperTower

@[expose] public section

/-! The last dyadic quadratic sign at upper level two.
The three-digit argument of RootBreak works for arbitrary finite residue fields
when two itself is a uniformizer. The radicand can be any uniformizer. -/

noncomputable section
namespace UnitDistance.BinaryTower.Ramification.Compare

open UnitDistance.MixedTower.Local
open LocalFieldTheory RamificationTheory RamificationTheory.LocalField
open RamificationTheory.HilbertRamification.Higher
open ValuationTheory.DiscreteValuationField IsDiscreteValuationRing
open LocalFieldTheory.DiscreteValuationField.ValuedExtension
open scoped ValuativeRel Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

section

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    (B : CompleteDVF.{0,0} K) (T : CompleteDVF.{0,0} L)
    [B.valuation.HasExtension T.valuation] [FiniteDimensional K L]
    [Algebra.IsSeparable K L]
    (h : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
      B.toDVF T.toDVF)
local notation "A" => B.valuationSubring
local notation "O" => T.valuationSubring
local notation "𝔪" => T.maximalIdeal
local notation "g" => valuationSubringAutOfUniqueExtension h

theorem full_uniformizer (h2 : Irreducible (2:A)) {t : A} (ht : Irreducible t)
    {x : L} (hx : x^2 = algebraMap K L (t : K)) (hn : Module.finrank K L ≤ 2) :
    upperRamificationGroupOfUniqueExtension h 2 = ⊤ := by
  obtain ⟨u,hu⟩ := integral_root B T hx
  obtain ⟨he,hf,_,hi⟩ := quadratic_index B T ht hu hn
  have htwo : (2:O) ∈ 𝔪^2 := by
    have ha := addVal_integerMap_eq_ramificationIndex_of_irreducible B T h2
    change addVal O (algebraMap A O 2) = _ at ha
    rw [map_ofNat,he] at ha
    exact (mem_maximalIdeal_pow_iff_addVal_ge _ _).mpr ha.ge
  apply full_upper B T h
  apply top_unique
  intro σ _
  have hs : (g σ u)^2 = u^2 := by rw [← map_pow,hu,fixed_integer]
  have hfix : g σ u-u ∈ 𝔪^3 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hh|hh
    · rw [hh,sub_self]; exact Ideal.zero_mem _
    rw [hh,show -u-u = -(2*u) by ring,show (3:ℕ) = 2+1 from rfl,pow_succ]
    apply (𝔪^2 * 𝔪).neg_mem
    exact Ideal.mul_mem_mul htwo (show u ∈ 𝔪 by
      rw [show 𝔪 = _ from hi.maximalIdeal_eq,Ideal.mem_span_singleton])
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,mem_lowerRamificationGroup_nat_iff]
  exact fixed_digits B T h σ hf hi hfix 3 le_rfl

end

open Polynomial

variable (K M : Type) [Field K] [Field M] [Algebra K M]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [FiniteDimensional K M] [IsGalois K M] [CharZero K]

/-- In any finite Galois overfield, upper level two moves the chosen root. -/
theorem move_uniformizer (h2 : Irreducible (2:(localCompleteDVF K).valuationSubring))
    {t : (localCompleteDVF K).valuationSubring} (ht : Irreducible t)
    {r : M} (hr : r^2 = algebraMap K M (t:K)) :
    ∃ σ ∈ localUpperRamificationGroup K M 2, σ r ≠ r := by
  let L := IntermediateField.adjoin K ({r} : Set M)
  let y : L := ⟨r,IntermediateField.mem_adjoin_simple_self K r⟩
  have hi := (Algebra.IsAlgebraic.isAlgebraic (R:=K) r).isIntegral
  let : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional hi
  have hd : Module.finrank K L ≤ 2 := by
    let p := X^2 - C (t:K)
    have hp : p.natDegree = 2 := by rw [natDegree_sub_C,natDegree_X_pow]
    have he : aeval r p = 0 := by
      simp only [p,map_sub,map_pow,aeval_X,aeval_C,hr,sub_self]
    change Module.finrank K (IntermediateField.adjoin K {r}) ≤ 2
    rw [IntermediateField.adjoin.finrank hi,← hp]
    exact natDegree_le_of_dvd (minpoly.dvd K r he)
      (ne_zero_of_natDegree_gt (show 0 < p.natDegree by rw [hp]; decide))
  have hy : y^2 = algebraMap K L (t:K) := Subtype.ext hr
  let B := localCompleteDVF K
  let T := chosenLocalExtensionCompleteDVF K L
  obtain ⟨u,hu⟩ := integral_root B T (t:=t) hy
  have hdeg := (quadratic_index B T ht hu hd).2.2.1
  let : Algebra.IsQuadraticExtension K L := {finrank_eq_two' := hdeg}
  have hfull : localUpperRamificationGroup K L 2 = ⊤ :=
    full_uniformizer B T (chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension K L)
      h2 ht hy hd
  have : Nontrivial Gal(L/K) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,hdeg]
    decide)
  obtain ⟨τ,hτ⟩ := exists_ne (1 : Gal(L/K))
  have hm : τ ∈ localUpperRamificationGroup K L 2 := by rw [hfull]; trivial
  rw [← upper_restrict K L M 2] at hm
  obtain ⟨σ,hσ,rfl⟩ := hm
  refine ⟨σ,hσ,?_⟩
  intro hfix
  have he : res K L M σ y = y :=
    Subtype.ext ((σ.restrictNormal_commutes L y).trans hfix)
  have hhom : (res K L M σ).toAlgHom = (1 : Gal(L/K)).toAlgHom := by
    apply IntermediateField.adjoin_algHom_ext
    intro x hx
    have hx' : x = r := hx
    subst x
    exact he
  apply hτ
  exact AlgEquiv.ext fun a => DFunLike.congr_fun hhom a

end UnitDistance.BinaryTower.Ramification.Compare
