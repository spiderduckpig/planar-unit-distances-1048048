module

public import UnitDistance.Octic.Group.Difference
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import UnitDistance.FilteredHilbert

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Contractions for the augmentation filtration

A linear form which vanishes on the (d+1)st power defines a diagonal
operator on the group basis. It lowers augmentation degree by at most d.
On the right of a degree d group difference the commutation formula has
only one extra term. For d = 1 this gives the familiar derivation by a
character. The same argument in degree two handles the Frobenius square.
-/

noncomputable section
namespace UnitDistance.Octic.Short
open GroupAugmentation

variable {P : Type} [Group P]
abbrev K := ZMod 2
abbrev R (P : Type) [Group P] := A K P
abbrev Fil (P : Type) [Group P] := power K P

def letter (g : P) := delta K g - 1

@[simp] theorem aug_letter (g : P) : augmentation K P (letter g) = 0 := by simp [letter]

theorem letter_one (g : P) : letter g ∈ Fil P 1 := by
  rw [Fil,power_one]
  exact aug_letter g

def rightMul (u : R P) : R P →ₗ[K] R P where
  toFun x := x * u
  map_add' a b := add_mul a b u
  map_smul' a b := smul_mul_assoc a b u

@[simp] theorem rightMul_apply (x u : R P) : rightMul u x = x*u := rfl

namespace Contract

variable (φ : R P →ₗ[K] K)

def op : R P →ₗ[K] R P :=
  Difference.eval K (fun g => φ (delta K g) • delta K g)

@[simp] theorem op_delta (g : P) :
    op φ (delta K g) = φ (delta K g) • delta K g := Difference.eval_delta _ _ _

theorem translate (x : R P) (g : P) :
    op φ (x * letter g) = op φ x * letter g +
      op (φ.comp (rightMul (letter g))) x * delta K g := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [add_mul, map_add, hx, hy, map_add, map_add, add_mul, add_mul]
    abel
  | single h c =>
    have e : MonoidAlgebra.single h c = c • delta K h := by simp [delta]
    rw [e, smul_mul_assoc, map_smul, map_smul, map_smul, smul_mul_assoc, smul_mul_assoc,
      ← smul_add]
    congr 1
    simp only [letter, mul_sub, mul_one, map_sub, op_delta, LinearMap.comp_apply,
      rightMul_apply, smul_mul_assoc, delta_mul, sub_smul, sub_mul]
    abel

theorem translate_top {d : ℕ} (hφ : Fil P (d+1) ≤ LinearMap.ker φ) (g : P)
    (hg : letter g ∈ Fil P d) (x : R P) :
    op φ (x * letter g) = op φ x * letter g + φ (letter g) • (x * delta K g) := by
  rw [translate]
  have he : op (φ.comp (rightMul (letter g))) x = φ (letter g) • x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, hx, hy, smul_add]
    | single h c =>
      have e : MonoidAlgebra.single h c = c • delta K h := by simp [delta]
      have hz : φ (letter h * letter g) = 0 := hφ (by
        rw [Nat.add_comm]
        exact mul_mem_add K P (letter_one h) hg)
      rw [show letter h = delta K h - 1 from rfl, sub_mul, one_mul, map_sub, sub_eq_zero] at hz
      rw [e, map_smul, op_delta, LinearMap.comp_apply, rightMul_apply, hz, smul_comm]
  rw [he, smul_mul_assoc]

theorem lower (n d : ℕ) (hφ : Fil P (d+1) ≤ LinearMap.ker φ)
    (x : R P) (hx : x ∈ Fil P n) : op φ x ∈ Fil P (n-d) := by
  induction n generalizing d φ x with
  | zero => simp [Fil]
  | succ n ih =>
    change x ∈ Submodule.span K _ at hx
    induction hx using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
    | mem x hx =>
      obtain ⟨a,ha,b,hb,rfl⟩ := hx
      suffices he : op φ (a*b) - augmentation K P b • op φ a ∈ Fil P (n+1-d) by
        simpa only [hb, zero_smul, sub_zero] using he
      clear hb
      induction b using MonoidAlgebra.induction_linear with
      | zero => simp
      | add u v hu hv =>
        rw [mul_add,map_add,map_add,add_smul,add_sub_add_comm]
        exact Submodule.add_mem _ hu hv
      | single g c =>
        have e : MonoidAlgebra.single g c = c • delta K g := by simp [delta]
        rw [augmentation_single,e,mul_smul_comm,map_smul,← smul_sub,← map_sub]
        apply Submodule.smul_mem
        rw [show a * delta K g - a = a * letter g by rw [letter,mul_sub,mul_one],translate]
        apply Submodule.add_mem
        · exact power_antitone K P (by omega : n+1-d ≤ n-d+1)
            (mul_mem_succ K P (ih _ _ hφ _ ha) (aug_letter _))
        · apply mul_mem_right
          cases d with
          | zero =>
            have hz : φ.comp (rightMul (letter g)) = 0 := by
              apply LinearMap.ext
              intro x
              exact hφ (mul_mem_left K P 1 x _ (letter_one g))
            rw [hz]
            have he : op (0 : R P →ₗ[K] K) a = 0 := by
              clear ha
              induction a using MonoidAlgebra.induction_linear with
              | zero => simp
              | add x y hx hy => simp [hx,hy]
              | single h c =>
                rw [show MonoidAlgebra.single h c = c • delta K h by simp [delta]]
                simp
            rw [he]
            exact Submodule.zero_mem _
          | succ d =>
            rw [Nat.succ_sub_succ_eq_sub]
            apply ih _ d _ _ ha
            exact fun _ hu => hφ (mul_mem_succ K P hu (aug_letter g))

theorem dual_of_notMem {U : Submodule K (R P)} {x : R P} (hx : x ∉ U) :
    ∃ φ : R P →ₗ[K] K, U ≤ LinearMap.ker φ ∧ φ x = 1 := by
  obtain ⟨f,hf,hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  have h : ∀ a : K, a ≠ 0 → a = 1 := by decide +kernel
  refine ⟨f, ?_, h _ hf⟩
  intro y hy
  have hm : f y ∈ U.map f := ⟨y,hy,rfl⟩
  rw [hz] at hm
  exact hm

end Contract
end UnitDistance.Octic.Short
