module

public import UnitDistance.BinaryTower.TransportUltimate

@[expose] public section

/-! Restrict to the finite constants. The fixed field of this
restriction inside U is exactly the copy of B, by the degree-two
bound on constants. Thus every Frobenius exponent occurs. -/
namespace UnitDistance.BinaryTower.Ramification.Compare.Transport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section

open UnitDistance.BinaryTower.Ramification.Local
open Slope Slope.Coordinates IsLocalRing
open FiniteField
open ValuationTheory.DiscreteValuationField ValuedExtension

variable (k : Type) [Field k] [Fintype k]
    {E B U : Type} [Field E] [Field B] [Field U] [Fintype B] [Fintype U]
    [Algebra (Laurent k) E] [FiniteDimensional (Laurent k) E] [IsGalois (Laurent k) E]
    (T : CompleteDVF.{0,0} E) (c : B →+* T.valuationSubring) (j : U →+* E)

local notation "P" => Gal(E/Laurent k)
local notation "H₀" => H k T c


theorem fixes_card (g : H₀) {x : E} (hx : x^Fintype.card B = x) : (g:P) x = x := by
  obtain ⟨b,rfl⟩ := field_range ((algebraMap T.valuationSubring E).comp c) hx
  exact g.property b

include c j in
theorem clock_algebra {l : ℕ} (hU : Fintype.card U = (Fintype.card B)^l) :
    Nonempty (Algebra B U) := by
  let e := (algebraMap T.valuationSubring E).comp c
  have h (x : B) : ∃ y : U, j y = e x := by
    apply field_range j
    rw [hU]
    clear hU
    induction l with
    | zero => rw [pow_zero,pow_one]
    | succ l ih => rw [pow_succ,pow_mul,ih,← map_pow,FiniteField.pow_card]
  choose p hp using h
  let ψ : B →+* U :=
    { toFun := p
      map_one' := j.injective (by rw [hp,map_one,map_one])
      map_zero' := j.injective (by rw [hp,map_zero,map_zero])
      map_add' a b := j.injective (by simp only [hp,map_add])
      map_mul' a b := j.injective (by simp only [hp,map_mul]) }
  exact ⟨ψ.toAlgebra⟩

variable [Algebra B U]

theorem restrict_clock (g : H₀) :
    ∃ a : Gal(U/B), ∀ x, (g:P) (j x) = j (a x) := by
  have h (x : U) : ∃ y : U, j y = (g:P) (j x) := by
    apply field_range j
    rw [← map_pow,← map_pow,FiniteField.pow_card]
  choose p hp using h
  let ψ : U →ₐ[B] U :=
    { toFun := p
      map_one' := j.injective (by rw [hp,map_one,map_one])
      map_zero' := j.injective (by rw [hp,map_zero,map_zero])
      map_add' a b := j.injective (by simp only [hp,map_add])
      map_mul' a b := j.injective (by simp only [hp,map_mul])
      commutes' x := j.injective (by
        rw [hp]
        apply fixes_card k T c g
        rw [← map_pow,← map_pow,FiniteField.pow_card]) }
  exact ⟨AlgEquiv.ofBijective ψ (Finite.injective_iff_bijective.mp ψ.injective),
    fun x => (hp x).symm⟩

theorem constants_action (hB : Fintype.card B = (Fintype.card k)^2) (hH : (H₀).index = 2) :
    ∃ π : H₀ →* Gal(U/B), Function.Surjective π ∧ ∀ (g : H₀) x, (g:P) (j x) = j (π g x) := by
  choose a ha using restrict_clock k T c j
  let π : H₀ →* Gal(U/B) :=
    { toFun := a
      map_one' := by
        ext x
        exact j.injective (ha 1 x).symm
      map_mul' g h := by
        ext x
        apply j.injective
        rw [← ha,AlgEquiv.mul_apply,← ha,← ha]
        rfl }
  refine ⟨π,?_,ha⟩
  let D := IntermediateField.fixedField π.range
  let : Fintype D := Fintype.ofFinite D
  have hD : Fintype.card D ≤ (Fintype.card k)^2 := by
    by_contra! hh
    obtain ⟨g,hg⟩ := clock_proper k T c (j.comp D.val.toRingHom) hH hh
    apply hg
    intro x
    change (g:P) (j x) = j x
    rw [ha]
    exact congrArg j ((IntermediateField.mem_fixedField_iff _ _).mp x.property (π g)
      (show π g ∈ π.range from ⟨g,rfl⟩))
  have hd : D = ⊥ := by
    rw [← hB,Module.card_eq_pow_finrank (K:=B) (V:=D)] at hD
    rw [← IntermediateField.finrank_eq_one_iff]
    exact le_antisymm ((Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp
      (show Fintype.card B ^ Module.finrank B D ≤ Fintype.card B ^ 1 by rwa [pow_one]))
      Module.finrank_pos
  unfold D at hd
  apply MonoidHom.range_eq_top.mp
  rw [← IntermediateField.fixingSubgroup_fixedField π.range,hd,IntermediateField.fixingSubgroup_bot]


end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
