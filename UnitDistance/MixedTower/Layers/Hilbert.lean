module

public import UnitDistance.MixedTower.Layers.Transfer
public import UnitDistance.MixedTower.Local.Bounds

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
open NumberField IsDedekindDomain UnitDistance.NumberFieldAnalysis
open scoped Classical
namespace UnitDistance.MixedTower.Layers

variable {B K : Type} [Field B] [NumberField B] [Field K] [NumberField K] [Algebra B K]

open RamificationTheory.HilbertRamification.Higher
open RamificationTheory.HilbertRamification
open ValuationTheory.DiscreteValuationField

variable {F E : Type} [Field F] [Field E] [Algebra F E]
    {base : DVF F} {target : DVF E}
    [base.valuation.HasExtension target.valuation]
    [FiniteDimensional F E] [IsGalois F E]
    [Algebra.IsSeparable base.residueField target.residueField]
    (h : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension base target)

local instance : Fintype Gal(E/F) := Fintype.ofFinite _
local notation "R" => target.valuationSubring
local notation "act" => valuationSubringAutOfUniqueExtension h

theorem test_generator (d : ℕ) (hd : Local.hilbertSum h ≤ d) :
    ∃ a : R, a ∉ target.maximalIdeal ∧
      ∏ σ ∈ Finset.univ.erase (1 : Gal(E/F)), (a - act σ a) ∉ target.maximalIdeal ^ (d+1) := by
  let a : R := chosenRamificationGeneratorOfUniqueExtension h
  have ha := chosenRamificationGeneratorOfUniqueExtension_adjoin_eq_top h
  have hi : Function.Injective (fun σ => act σ a) :=
    valuationSubringAutOfUniqueExtension_generator_injective h ha
  have hne : ∀ σ ∈ Finset.univ.erase (1 : Gal(E/F)), a ≠ act σ a := by
    intro σ hσ he
    have hid : act 1 a = a := valuationSubringAutOfUniqueExtension_one_apply h a
    exact (Finset.mem_erase.mp hσ).1 (hi (he.symm.trans hid.symm))
  have hh : Ideal.span ({∏ σ ∈ Finset.univ.erase (1 : Gal(E/F)), (a - act σ a)} : Set R) =
      target.maximalIdeal ^ Local.hilbertSum h := by
    rw [Local.span_prod_sub_eq_pow a (fun σ => act σ a) _ hne]
    unfold Local.hilbertSum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Gal(E/F))),
      intrinsicRamificationNumberOfUniqueExtension_one, ENat.toNat_top,zero_add]
    rfl
  have hm : ∏ σ ∈ Finset.univ.erase (1 : Gal(E/F)),
      (a - act σ a) ∉ target.maximalIdeal ^ (d+1) := by
    rw [← Ideal.span_singleton_le_iff_mem,hh]
    exact (target.maximalIdeal.pow_right_strictAnti target.maximalIdeal_ne_bot
      (Ideal.IsMaximal.ne_top inferInstance) (Nat.lt_succ_of_le hd)).not_ge
  by_cases he : a ∈ target.maximalIdeal
  · refine ⟨a+1,?_,?_⟩
    · intro h'
      exact target.maximalIdeal.one_notMem (by simpa using target.maximalIdeal.sub_mem h' he)
    · simpa only [map_add,map_one,add_sub_add_right_eq_sub] using hm
  exact ⟨a,he,hm⟩

theorem lift_bound [IsGalois B K] {v : Place B} (P : PrimeFiber B K v)
    (c : Comparison B P.1 R Gal(E/F)) (hc : c.action = act)
    {q : Bool} (b : Local.Bounds h q) (Q : PrimeFiber B K v) :
    ¬ Q.1.asIdeal ^ ((if q then 4454 else 1102 : ℕ)+1) ∣ differentIdeal (𝓞 B) (𝓞 K) := by
  obtain ⟨a,ha,hd⟩ := test_generator h _ (Local.hilbertSum_bound h b)
  apply c.transfer a ha _ _ Q
  rwa [hc]

end UnitDistance.MixedTower.Layers
