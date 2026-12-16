module

public import UnitDistance.MixedTower.Sieve.Prime
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.FinCases

@[expose] public section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-!
# Eleven separating primes for the S-unit basis

For each coordinate we certify one prime of degree one at which that
coordinate alone has nonsquare residue. No enumeration of subsets is needed.
-/

namespace UnitDistance.MixedTower.Sieve

private def separates (j : Fin 11) (p i r u v : ℕ) : Prop :=
  p.Prime ∧ 5 < p ∧ p < 4194304 ∧ checkFrame p i r u v ∧
  ∀ k : Fin 11, symbol p (value p i r u v k) = if k = j then p-1 else 1

private theorem coordinate (j : Fin 11) :
    ∃ p i r u v : ℕ, separates j p i r u v := by
  fin_cases j
  · exact ⟨2633, 1224, 1374, 1719, 1653, by norm_num, by decide, by decide, by decide +kernel,
      by decide +kernel⟩
  · exact ⟨2897, 1777, 1957, 2466, 1168, by norm_num, by decide, by decide, by decide +kernel,
      by decide +kernel⟩
  · exact ⟨40129, 15456, 918, 27801, 28890, by norm_num, by decide, by decide, by decide +kernel,
      by decide +kernel⟩
  · exact ⟨39541, 14353, 19671, 7929, 1801, by norm_num, by decide, by decide, by decide +kernel,
      by decide +kernel⟩
  · exact ⟨65761, 4367, 40748, 45565, 53082, by norm_num, by decide, by decide, by decide +kernel,
      by decide +kernel⟩
  · exact ⟨387169, 242891, 338695, 225891, 75852, by norm_num, by decide, by decide, by decide +kernel,
      by decide +kernel⟩
  · exact ⟨387169, 242891, 338695, 161278, 311317, by norm_num, by decide, by decide, by decide +kernel,
      by decide +kernel⟩
  · exact ⟨387169, 144278, 338695, 225891, 311317, by norm_num, by decide, by decide, by decide +kernel,
      by decide +kernel⟩
  · exact ⟨1024609, 244855, 159152, 516492, 726001, by norm_num, by decide, by decide, by decide +kernel,
      by decide +kernel⟩
  · exact ⟨327721, 211459, 69799, 123220, 265774, by norm_num, by decide, by decide, by decide +kernel,
      by decide +kernel⟩
  · exact ⟨327721, 116262, 69799, 123220, 61947, by norm_num, by decide, by decide, by decide +kernel,
      by decide +kernel⟩

theorem independent (S : Finset (Fin 11)) (hS : S.Nonempty) :
    ∃ p : ℕ, p.Prime ∧ 5 < p ∧ ∃ i r u v : ZMod p, Frame i r u v ∧
      ¬IsSquare (∏ j ∈ S, rad j i r u v) := by
  obtain ⟨j,hj⟩ := hS
  obtain ⟨p,i,r,u,v,hp,hl,hb,hF,h⟩ := coordinate j
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨p,hp,hl,i,r,u,v,checkFrame_sound hF,?_⟩
  intro hs
  apply power_ne_neg_one (by omega) hs
  rw [← Finset.prod_pow]
  have hv (k : Fin 11) :
      rad k (i : ZMod p) r u v ^ ((p - 1) / 2) = if k = j then -1 else 1 := by
    rw [← value_cast _ _ _ _ _ hp.pos, ← symbol_cast hb, h]
    split <;> simp [cast_sub_one hp.pos]
  rw [Finset.prod_eq_single_of_mem j hj]
  · simpa using hv j
  · intro k _ hkj
    simpa [hkj] using hv k

end UnitDistance.MixedTower.Sieve
