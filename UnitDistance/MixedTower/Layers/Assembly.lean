module

public import UnitDistance.MixedTower.Layers.Log
public import UnitDistance.MixedTower.Layers.Tame
public import UnitDistance.MixedTower.Analytic.Limits
public import UnitDistance.MixedTower.Arithmetic.Conjugation

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
open NumberField IsDedekindDomain UnitDistance.NumberFieldAnalysis
open scoped Classical
namespace UnitDistance.MixedTower

open NumberField.ComplexEmbedding

/-- Ambient layers before selecting the intermediate fields. Their
local ramification indices at 2 can vary. -/
structure Layer (K : Type) [Field K] [NumberField K] (φ : K →+* ℂ) (c : Gal(K/ℚ)) : Prop where
  conj : IsConj φ c
  roots : ∃ a i r b : K, a^2 = -2 ∧ i^2 = -1 ∧ r^2 = 3 ∧ b^2 = -15
  index : 67108864 ≤ (Subgroup.centralizer ({c} : Set Gal(K/ℚ))).index
  disc : Real.log (rootDiscriminant K) ≤ Witness.ambientLog
  counts : Witness.AmbientCensus K
  sparse : Sparse K

end UnitDistance.MixedTower

namespace UnitDistance.MixedTower.Layers

variable {B K : Type} [Field B] [NumberField B] [Field K] [NumberField K] [Algebra B K]

open NumberField.ComplexEmbedding

private theorem normalize (D : Base.Data B) (q a b : ℕ)
    (ha : 0 < a) (h : primeNormCount K q * a = b * Module.finrank B K) :
    normalizedPrimeNormCount K q = b / ((a : ℝ) * 8) := by
  have he := congrArg (Nat.cast : ℕ → ℝ) h
  rw [Nat.cast_mul,Nat.cast_mul] at he
  have hd : 0 < (Module.finrank B K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  rw [normalizedPrimeNormCount,← Module.finrank_mul_finrank ℚ B K,D.degree,
    Nat.cast_mul,Nat.cast_ofNat]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [← mul_assoc,he]
  ring

theorem census (D : Base.Data B) (s : Splitting B K) : Witness.AmbientCensus K := by
  intro v
  fin_cases v
  · refine (normalize D 81 4 1 (by decide) ?_).trans ?_
    · rw [s.count_81 D,one_mul]
    · norm_num [Witness.ambientIndex,Witness.residueDegree]
  · refine (normalize D 25 4 2 (by decide) (s.count_25 D)).trans ?_
    norm_num [Witness.ambientIndex,Witness.residueDegree]
  · refine (normalize D 2401 2 4 (by decide) (s.count_2401 D)).trans ?_
    norm_num [Witness.ambientIndex,Witness.residueDegree]
  · refine (normalize D 256 8192 10 (by decide) (s.count_256 D)).trans ?_
    norm_num [Witness.ambientIndex,Witness.residueDegree]

/-- The octic base supplies the two remaining square roots. -/
theorem roots (D : Base.Data B) (a r : K) (ha : a^2 = -2) (hr : r^2 = 3) :
    ∃ a i r b : K, a^2 = -2 ∧ i^2 = -1 ∧ r^2 = 3 ∧ b^2 = -15 := by
  let i := algebraMap B K D.i
  let s := algebraMap B K D.r
  have hi : i^2 = -1 := by unfold i; rw [← map_pow,D.i_sq,map_neg,map_one]
  have hs : s^2 = 15 := by unfold s; rw [← map_pow,D.r_sq,map_ofNat]
  exact ⟨a,i,r,i*s,ha,hi,hr,by rw [mul_pow,hi,hs,neg_one_mul]⟩

theorem layer (D : Base.Data B) (s : Splitting B K) (hd : DyadicBound s)
    (φ : K →+* ℂ) (c : Gal(K/ℚ)) (hc : IsConj φ c)
    (a r : K) (ha : a^2 = -2) (hr : r^2 = 3)
    (hi : 67108864 ≤ (Subgroup.centralizer ({c} : Set Gal(K/ℚ))).index) (hs : Sparse K) :
    MixedTower.Layer K φ c :=
  ⟨hc,roots D a r ha hr,hi,log_rd D s (tame_bound s) hd,census D s,hs⟩

end UnitDistance.MixedTower.Layers
