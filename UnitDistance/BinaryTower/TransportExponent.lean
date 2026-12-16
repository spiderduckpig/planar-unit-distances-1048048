module

public import UnitDistance.BinaryTower.TransportPhase

@[expose] public section

/-! The finite constant clock is additive modulo the full
period and unchanged by conjugation from the smaller base. -/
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


structure Clock (f l : ℕ) (n : H₀ → ℕ) : Prop where
  bound : ∀ g, n g < l
  act : ∀ (g : H₀) (z : E), z^(2^(f*l)) = z → (g:P) z = z^(2^(f*n g))
  add : ∀ g h, n (g*h) ≡ n g + n h [MOD l]
  conj : ∀ σ : P, ∀ g, n (MulAut.conjNormal σ g) = n g
  zero : ∀ g, n g = 0 ↔ g ∈ clockKernel k T c j
  onto : ∀ m < l, ∃ g, n g = m

theorem clock_exists {f l : ℕ} (hB : Fintype.card B = 2^f) (hU : Fintype.card U = 2^(f*l))
    (hb : Fintype.card B = (Fintype.card k)^2) (hH : (H₀).index = 2) :
    ∃ n : H₀ → ℕ, Clock k T c j f l n := by
  have hl : Fintype.card U = (Fintype.card B)^l := by rw [hB,← pow_mul,hU]
  obtain ⟨hA⟩ := clock_algebra T c j hl
  have hr : Module.finrank B U = l := by
    apply (Nat.pow_right_injective (Fintype.one_lt_card : 1 < Fintype.card B))
    exact (Module.card_eq_pow_finrank (K:=B) (V:=U)).symm.trans hl
  obtain ⟨π,hs,hπ⟩ := constants_action k T c j hb hH
  let φ := frobeniusAlgEquivOfAlgebraic B U
  choose a ha using fun g : H₀ => (bijective_frobeniusAlgEquivOfAlgebraic_pow B U).2 (π g)
  let n : H₀ → ℕ := fun g => (a g).val
  have hn (g : H₀) : φ ^ n g = π g := ha g
  have hφ : orderOf φ = l := (orderOf_frobeniusAlgEquivOfAlgebraic B U).trans hr
  have hlt (g : H₀) : n g < l := hr ▸ (a g).isLt
  have hi (g : H₀) (d : ℕ) (hd : d < l) (he : π g = φ^d) : n g = d := by
    have hh := pow_eq_pow_iff_modEq.mp ((hn g).trans he)
    rw [hφ] at hh
    exact Nat.ModEq.eq_of_lt_of_lt hh (hlt g) hd
  have act (g : H₀) (z : E) (hz : z^(2^(f*l)) = z) : (g:P) z = z^(2^(f*n g)) := by
    rw [← hU] at hz
    obtain ⟨x,rfl⟩ := field_range j hz
    rw [hπ,← hn,AlgEquiv.coe_pow,coe_frobeniusAlgEquivOfAlgebraic_iterate,map_pow,hB,pow_mul]
  refine ⟨n,hlt,act,?_,?_,?_,?_⟩
  · intro g h
    rw [← hφ,← pow_eq_pow_iff_modEq,pow_add,hn,hn,hn,map_mul]
  · intro σ g
    apply hi _ _ (hlt g)
    rw [hn]
    apply AlgEquiv.ext
    intro x
    apply j.injective
    rw [← hπ,← hπ]
    have hx : (j x)^(2^(f*l)) = j x := by rw [← hU,← map_pow,FiniteField.pow_card]
    change σ ((g:P) (σ.symm (j x))) = _
    rw [act g (σ.symm (j x)) (by rw [← map_pow,hx]),map_pow,AlgEquiv.apply_symm_apply,act g _ hx]
  · intro g
    constructor
    · intro h x
      rw [hπ,← hn,h,pow_zero]
      rfl
    intro h
    apply hi _ _ (Nat.zero_lt_of_lt (hlt g))
    rw [pow_zero]
    apply AlgEquiv.ext
    intro x
    exact j.injective ((hπ g x).symm.trans (h x))
  intro d hd
  obtain ⟨g,hg⟩ := hs (φ^d)
  exact ⟨g,hi _ _ hd hg⟩


end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
