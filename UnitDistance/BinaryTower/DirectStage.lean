module

public import UnitDistance.BinaryTower.DirectVisible

@[expose] public section

/-! Each finite stage can have a different top field. Uniformly vanishing tails
force unbounded conjugation orbits. Neither a limiting prime density nor a
nested choice of stages is assumed. -/
namespace UnitDistance.BinaryTower.ProfileDirect
open NumberField NumberField.ComplexEmbedding Involutions DirectGrowth
open Direct (B)
open UnitDistance.GaloisConjugation UnitDistance.NumberFieldAnalysis Filter
open ProfileSix (forget forget_inj conj_square Doubled)
open Octic.Critical
open scoped Classical
set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 3100000
noncomputable section

variable {K : Type} [Field K] [NumberField K] [Algebra B K]

structure Stage {K : Type} [Field K] [NumberField K] [Algebra B K]
    (φ : K →+* ℂ) (c : Gal(K/ℚ)) (n : ℕ) : Prop where
  physical : IsConj φ c
  restricts : Restricts c
  imaginary : ∃ x : K, x^2 = -1
  marked : ∀ i, Doubled K (marks i)
  different : Ramification.Control K dyads
  first : quotientLayer (forget B K) c 1 ≤ 5
  estimate : ∃ L, Nonempty (Rows Gal(K/B) n L)

variable {φ : K →+* ℂ} {c : Gal(K/ℚ)}

theorem Stage.layer [IsGalois B K] {j n : ℕ} (h : Stage φ c n)
    (hm : CoinFive.limit ((j+1)^j) n < 1) : Layer φ c (j+1) := by
  refine ⟨h.physical,h.restricts,h.imaginary,h.marked,h.different,?_⟩
  obtain ⟨L,⟨D⟩⟩ := h.estimate
  exact many D _ _ forget_inj (conj_square h.physical)
    (h.restricts.stable h.physical) h.first (m:=j) hm

theorem sequence_from_stages (K : ℕ → Type)
    [∀ j, Field (K j)] [∀ j, NumberField (K j)] [∀ j, Algebra B (K j)]
    [∀ j, IsGalois B (K j)]
    (φ : ∀ j, K j →+* ℂ) (c : ∀ j, Gal(K j/ℚ))
    (h : ∀ j, Stage (φ j) (c j) j)
    (hz : ∀ L : Type, ∀ [Field L] [NumberField L], OnLine L) :
    Target := by
  choose a ha using fun j : ℕ => CoinFive.deadline ((j+1)^(j))
  exact sequence_from_layers (fun j => K (a j)) (fun j => φ (a j))
    (fun j => c (a j)) (fun j => (h (a j)).layer (ha j)) hz

theorem exponent_from_stages (K : ℕ → Type)
    [∀ j, Field (K j)] [∀ j, NumberField (K j)] [∀ j, Algebra B (K j)]
    [∀ j, IsGalois B (K j)]
    (φ : ∀ j, K j →+* ℂ) (c : ∀ j, Gal(K j/ℚ))
    (h : ∀ j, Stage (φ j) (c j) j)
    (hz : ∀ L : Type, ∀ [Field L] [NumberField L], OnLine L) :
    (1.048048 : ℝ) ≤
      limsup (fun n : ℕ => Real.log (Exponent.u n : ℝ) / Real.log (n : ℝ)) atTop :=
  Exponent.lower_bound (sequence_from_stages K φ c h hz)

end
end UnitDistance.BinaryTower.ProfileDirect
