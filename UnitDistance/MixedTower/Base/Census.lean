module

public import UnitDistance.MixedTower.Base.Norm
public import UnitDistance.MixedTower.Base.Places
public import UnitDistance.MixedTower.Base.Discriminant
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

/-!
# The complete Minkowski census outside S

The residue field contains i and z, so q = 1 mod 4 and
(-15)^((q-1)/4) = 1 modulo the characteristic. This short test leaves
eleven possible prime norms below 343. For each one, a witness has
norm exactly q times a small power of two.
-/

noncomputable section
open NumberField IsDedekindDomain UnitDistance.NumberFieldAnalysis UnitDistance.Sqrt241.Genus
namespace UnitDistance.MixedTower.Base

def candidate (q : ℕ) : Prop :=
  5 < q.minFac ∧ (q = q.minFac ∨ q = q.minFac^2) ∧ q % 4 = 1 ∧
    (q.minFac : ℤ) ∣ (-15 : ℤ)^((q-1)/4)-1

instance (q : ℕ) : Decidable (candidate q) := by unfold candidate; infer_instance

theorem census : ∀ q : Fin 343, candidate q →
    q.val ∈ ([49,121,289,113,137,173,197,229,241,257,293] : List ℕ) := by
  decide +kernel

theorem witness (q : ℕ) (hq : q < 343) (hc : candidate q) :
    ∃ (x : Oct) (k : ℕ), octNorm x = (q : ℤ) * 2^k := by
  have h := census ⟨q,hq⟩ hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨coords (-2) (-5) 2 0 1 1 (-1) 0,2,by decide +kernel⟩
  · exact ⟨coords 1 0 1 (-1) 0 2 0 0,0,by decide +kernel⟩
  · exact ⟨coords (-4) (-3) 2 (-2) 1 3 (-1) 0,2,by decide +kernel⟩
  · exact ⟨coords (-2) (-1) 0 2 0 (-2) (-1) 0,1,by decide +kernel⟩
  · exact ⟨coords (-4) (-3) 1 1 0 0 (-1) 0,3,by decide +kernel⟩
  · exact ⟨coords (-1) (-2) 1 1 0 0 (-1) 0,1,by decide +kernel⟩
  · exact ⟨coords (-3) (-4) 1 (-1) 1 1 (-1) 0,3,by decide +kernel⟩
  · exact ⟨coords (-1) (-2) 2 0 0 2 (-1) 0,2,by decide +kernel⟩
  · exact ⟨coords (-6) (-1) 2 (-2) 2 0 (-1) 1,0,by decide +kernel⟩
  · exact ⟨coords (-3) 8 5 1 (-5) 1 1 2,3,by decide +kernel⟩
  · exact ⟨coords (-2) (-1) 0 (-2) 2 2 (-1) 0,1,by decide +kernel⟩

namespace Data
variable {B : Type} [Field B] [NumberField B] (D : Data B)
include D

theorem minkowski :
    (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces B *
      ((Module.finrank ℚ B).factorial / (Module.finrank ℚ B : ℝ) ^ (Module.finrank ℚ B) *
        √|(NumberField.discr B : ℝ)|) < 343 := by
  rw [D.degree,D.complexPlaces,D.discr]
  have hs : Real.sqrt 2916000000 = 54000 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  norm_num [hs,Nat.factorial]
  have h : 4 / Real.pi ≤ 4 / (3.14 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_d2.le
  have h4 := pow_le_pow_left₀ (by positivity) h 4
  norm_num at h4
  linarith

end Data
end UnitDistance.MixedTower.Base
