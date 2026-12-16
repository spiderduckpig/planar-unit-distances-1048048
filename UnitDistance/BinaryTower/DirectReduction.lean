module

public import UnitDistance.BinaryTower.DirectRank
public import UnitDistance.BinaryTower.DirectPhysical

@[expose] public section

/-! It suffices to construct finite nine-generator extensions stable
under the base involution. Neither their archimedean embeddings nor any
condition on the conjugation quotient needs to be specified. -/
namespace UnitDistance.BinaryTower.ProfileDirect
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open NumberField NumberFieldAnalysis
open scoped Classical
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Direct (B)
open ProfileSix (Doubled)
open Octic.Critical
open Filter

structure Arithmetic (K : Type) [Field K] [NumberField K] [Algebra B K] (n : ℕ) : Prop where
  stable : ∃ τ : Gal(K/ℚ), Restricts τ
  imaginary : ∃ x : K, x^2 = -1
  roots : ∃ w : Fin 4 → K, Lifts w
  marked : ∀ i, Doubled K (marks i)
  different : Ramification.Control K dyads
  span : ∃ u : Fin 9 → Gal(K/B), Subgroup.closure (Set.range u) = ⊤
  estimate : ∃ L, Nonempty (DirectGrowth.Rows Gal(K/B) n L)

theorem Arithmetic.stage {K : Type} [Field K] [NumberField K] [Algebra B K]
    [IsGalois B K] {n : ℕ} (h : Arithmetic K n) :
    ∃ (φ : K →+* ℂ) (c : Gal(K/ℚ)), Stage φ c n := by
  obtain ⟨τ,ht⟩ := h.stable
  obtain ⟨φ,c,hc,hr⟩ := physical ht
  obtain ⟨w,hw⟩ := h.roots
  obtain ⟨u,hu⟩ := h.span
  exact ⟨φ,c,hc,hr,h.imaginary,h.marked,h.different,
    hw.first hr hc (TenGrowth.first_le u hu),h.estimate⟩

theorem sequence_from_arithmetic (K : ℕ → Type)
    [∀ n, Field (K n)] [∀ n, NumberField (K n)] [∀ n, Algebra B (K n)]
    [∀ n, IsGalois B (K n)] (h : ∀ n, Arithmetic (K n) n)
    (hz : ∀ L : Type, ∀ [Field L] [NumberField L], OnLine L) :
    Target := by
  choose φ c hc using fun n => (h n).stage
  exact sequence_from_stages K φ c hc hz

theorem exponent_from_arithmetic (K : ℕ → Type)
    [∀ n, Field (K n)] [∀ n, NumberField (K n)] [∀ n, Algebra B (K n)]
    [∀ n, IsGalois B (K n)] (h : ∀ n, Arithmetic (K n) n)
    (hz : ∀ L : Type, ∀ [Field L] [NumberField L], OnLine L) :
    (1.048048 : ℝ) ≤
      limsup (fun n : ℕ => Real.log (Exponent.u n : ℝ) / Real.log (n : ℝ)) atTop :=
  Exponent.lower_bound (sequence_from_arithmetic K h hz)

end

end UnitDistance.BinaryTower.ProfileDirect
