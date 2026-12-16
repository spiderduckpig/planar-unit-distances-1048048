module

public import UnitDistance.BinaryTower.TransportUnits

@[expose] public section

/-! Convert the measured signs to their actual binary labels.
Move the eighth power from the translation to the residue map by
Frobenius invariance of the finite-field trace. -/
namespace UnitDistance.BinaryTower.Ramification.Compare.Transport
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section


open NumberField LocalFieldTheory RamificationTheory.LocalField IsLocalRing
open scoped ValuativeRel NumberField
open DirectRelations DirectRelations.Eleven
open Direct (B)

variable (j : Fin 2)


open ValuationTheory.DiscreteValuationField
open Slope Slope.Coordinates

section
variable {L E : Type} [Field L] [Fintype L] [CharP L 2] [Field E] [CharP E 2]
    (c : L →+* E) (v : L ≃+* ResidueField (localCompleteDVF (Adic j)).valuationSubring)
local notation "d₀" => (2*(4+j.val))

def digitMap : 𝓞 B →+* E :=
  c.comp ((iterateFrobenius L 2 (d₀-3)).comp (v.symm.toRingHom.comp (toResidue j)))

omit [Fintype L] [CharP E 2] in
theorem digitMap_param : digitMap j c v (param j) = 0 := by
  simp only [digitMap,RingHom.comp_apply,toResidue_param,map_zero]

include v in
omit [CharP L 2] in
theorem degree_card : Fintype.card L = 2^d₀ := by
  exact Nat.card_eq_fintype_card.symm.trans ((Nat.card_congr v.toEquiv).trans (dyad_card j))

theorem digit_shift (x : 𝓞 B) (a : L) :
    (∑ t : Fin d₀, (c (v.symm (toResidue j x)) * c a ^ 8)^(2^t.val)) =
    ∑ t : Fin d₀, digitMap j c v x ^ (2^t.val) * c a ^ (2^t.val) := by
  let b := v.symm (toResidue j x)
  let y := c b * c a ^ 8
  have hh : y^(2^d₀) = y := by
    change (c b * c a ^ 8) ^ _ = c b * c a ^ 8
    rw [← map_pow,← map_mul,← map_pow,← degree_card j v,FiniteField.pow_card]
  have hx : (a^8)^(2^(d₀-3)) = a := by
    rw [← pow_mul,show 8 * (2:ℕ)^(d₀-3) = 2^d₀ by
      rw [show 8 = (2:ℕ)^3 by decide,← pow_add,show 3+(d₀-3) = d₀ by omega],
      ← degree_card j v,FiniteField.pow_card]
  have hy : y^(2^(d₀-3)) = digitMap j c v x * c a := by
    change (c b * c a ^ 8) ^ _ = c (b^(2^(d₀-3))) * c a
    rw [mul_pow,← map_pow c b,← map_pow c a,← map_pow c (a^8),hx]
  have he := trace_shift hh (d₀-3)
  rw [hy] at he
  simpa only [y,b,trace,← Fin.sum_univ_eq_sum_range,mul_pow] using he.symm

end


variable {k E L U : Type} [Field k] [Field E] [Field L] [Field U]
    [Fintype k] [Fintype L] [Fintype U] [CharP E 2] [CharP L 2] [Algebra (ZMod 2) E]
    [Algebra (Laurent k) E] [FiniteDimensional (Laurent k) E] [IsGalois (Laurent k) E]
    {T : CompleteDVF.{0,0} E} {c : L →+* E} {b : U →+* E}
    {F : Type} [Field F] [Algebra F (Adic j)] [IsGalois F (Adic j)]
local notation "P" => Gal(E/Laurent k)
local notation "d₀" => (2*(4+j.val))

variable {α : Gal(E/Laurent k) → L} {l : ℕ} {z : ℝ}
    {v : L ≃+* ResidueField (localCompleteDVF (Adic j)).valuationSubring}
    {p : LocalGal j →* H k T (integral_constants T c)}
    {n : H k T (integral_constants T c) → ℕ}

theorem Readout.sign_read
    (h : Readout k T (integral_constants T c) b F (Adic j) (AlgebraicClosure (Adic j))
      (adicUnit j) (adicDigit j) d₀ α z v p)
    (hn : Clock k T (integral_constants T c) b d₀ l n)
    {Y : E} (hα : ∀ g : P, g Y = Y + c (α g))
    (g : LocalGal j) (hg : Even (n (p g))) (i : Fin 9) :
    algebraMap (ZMod 2) E ((χ (Eleven.res j g)).toAdd (Fin.castAdd 2 i)) =
      ∑ t : Fin d₀, (c (v.symm (toResidue j (digit i))) * c (α (p g)) ^ 8)^(2^t.val) := by
  let x := v.symm (toResidue j (digit i)) * α (p g)^8
  have hz : (χ (Eleven.res j g)).toAdd (Fin.castAdd 2 i) = 0 ↔ trace d₀ x = 0 :=
    (res_zero j _ g).trans (h.even_signs hn hα g hg i _ (adicUnit_root j i))
  have he : algebraMap (ZMod 2) E ((χ (Eleven.res j g)).toAdd (Fin.castAdd 2 i)) =
      c (trace d₀ x) := by
    by_cases hx : trace d₀ x = 0
    · rw [hz.mpr hx,hx,map_zero,map_zero]
    have h₁ := (trace_binary (show x^(2^d₀) = x by
      rw [← degree_card j v,FiniteField.pow_card])).resolve_left hx
    have h₂ := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ (mt hz.mp hx)
    rw [h₁,h₂,map_one,map_one]
  rw [he,trace_map,show c x = _ from (map_mul c _ _).trans
    (congrArg (fun a => c (v.symm (toResidue j (digit i))) * a) (map_pow c (α (p g)) 8))]
  exact (Fin.sum_univ_eq_sum_range _ _).symm

theorem Readout.sign_trace
    (h : Readout k T (integral_constants T c) b F (Adic j) (AlgebraicClosure (Adic j))
      (adicUnit j) (adicDigit j) d₀ α z v p)
    (hn : Clock k T (integral_constants T c) b d₀ l n)
    {Y : E} (hα : ∀ g : P, g Y = Y + c (α g))
    (g : LocalGal j) (hg : Even (n (p g))) (i : Fin 9) :
    algebraMap (ZMod 2) E ((χ (Eleven.res j g)).toAdd (Fin.castAdd 2 i)) =
      ∑ t : Fin d₀, digitMap j c v (digit i) ^ (2^t.val) * c (α (p g)) ^ (2^t.val) :=
  (h.sign_read j hn hα g hg i).trans (digit_shift j c v _ _)


end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
