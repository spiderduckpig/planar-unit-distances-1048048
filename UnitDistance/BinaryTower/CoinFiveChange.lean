module

public import UnitDistance.BinaryTower.DirectExtendRows
public import Mathlib.Data.Matrix.Basic

@[expose] public section

/-! Lifting a right inverse through the augmentation filtration. The
matrix entries need not commute. One correction increases the order
of every entry of the error by at least one. -/
namespace UnitDistance.BinaryTower.CoinFive.Change
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

open GroupAugmentation
open DirectGrowth.ExtendField (nilpotent)
variable {K U : Type} [Field K] [Group U] {I : Type} [Fintype I] [DecidableEq I]
  {t : ℕ}

def augmentationMatrix (a : I → I → A K U) : Matrix I I K :=
  (augmentation K U).mapMatrix (Matrix.of a)

theorem correction (A₁ C : Matrix I I (A K U))
    (hc : ∀ i j, (1-A₁*C) i j ∈ power K U 1) (n : ℕ) :
    ∃ B : Matrix I I (A K U), ∀ i j, (1-A₁*B) i j ∈ power K U n := by
  induction n with
  | zero => exact ⟨0,fun _ _ => by rw [power_zero]; trivial⟩
  | succ n ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨B+C*(1-A₁*B),fun i j => ?_⟩
    have he : 1-A₁*(B+C*(1-A₁*B)) = (1-A₁*C)*(1-A₁*B) := by
      rw [mul_add,← mul_assoc,sub_mul,one_mul,sub_add_eq_sub_sub]
    rw [he,Matrix.mul_apply,Nat.add_comm]
    exact Submodule.sum_mem _ (fun l _ => mul_mem_add K U (hc i l) (hB l j))

variable [Finite U] [CharP K 2]

theorem lift_right (hU : IsPGroup 2 U) (a : I → I → A K U)
    (c : Matrix I I K) (hc : augmentationMatrix a * c = 1) :
    ∃ B : Matrix I I (A K U), Matrix.of a * B = 1 := by
  let _ : Algebra (ZMod 2) K := (ZMod.castHom (dvd_refl 2) K).toAlgebra
  let C := (algebraMap K (A K U)).mapMatrix c
  have hC : (augmentation K U).mapMatrix C = c := by
    ext i j
    exact (augmentation K U).commutes (c i j) |>.trans (by simp)
  have hz : (augmentation K U).mapMatrix (1 - Matrix.of a * C) = 0 := by
    rw [map_sub,map_one,map_mul,hC]
    exact sub_eq_zero.mpr hc.symm
  have he (i j) : (1 - Matrix.of a * C) i j ∈ power K U 1 := by
    rw [power_one]
    exact congrArg (fun r : Matrix I I K => r i j) hz
  obtain ⟨B,hB⟩ := correction _ _ he (Nat.card U)
  refine ⟨B,?_⟩
  apply Eq.symm
  apply sub_eq_zero.mp
  apply Matrix.ext
  intro i j
  have hh := hB i j
  rw [nilpotent hU,Submodule.mem_bot] at hh
  exact hh

theorem inverse (hU : IsPGroup 2 U) (a : Fin t → Fin t → A K U)
    (ha : IsUnit (augmentationMatrix a)) :
    ∃ b : Fin t → Fin 12 → A K U, ∀ i l,
      ∑ j, a i j * b j l = if l.val = i.val then 1 else 0 := by
  have he : augmentationMatrix a * (↑ha.unit⁻¹ : Matrix _ _ K) = 1 := ha.unit.mul_inv
  obtain ⟨B,hB⟩ := lift_right hU a _ he
  refine ⟨fun j l => if h : l.val < t then B j ⟨l.val,h⟩ else 0,fun i l => ?_⟩
  by_cases h : l.val < t
  · simp only [dite_eq_left h]
    have hh := congrArg (fun r : Matrix (Fin t) (Fin t) (A K U) => r i ⟨l.val,h⟩) hB
    simpa only [Matrix.mul_apply,Matrix.of_apply,Matrix.one_apply,Fin.ext_iff,eq_comm] using hh
  simp [h,show l.val ≠ i.val by omega]

end
end UnitDistance.BinaryTower.CoinFive.Change
