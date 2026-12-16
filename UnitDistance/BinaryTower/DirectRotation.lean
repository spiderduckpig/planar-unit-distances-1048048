module

public import UnitDistance.BinaryTower.DirectTop
public import UnitDistance.BinaryTower.MapSeries

@[expose] public section

/-! Conjugation by a unit congruent to one is trivial on tangent
vectors. Reduce all the shifted letters to the same seven consecutive
residue classes for each row, without identifying the full equations. -/
namespace UnitDistance.BinaryTower.DirectCode.Symbols
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open Trace.Raw Trace.Raw.Code Slope

variable {A : Type} [Ring A] {H : ℕ → AddSubgroup A} {x : ℕ → A}

theorem orbit (_g : Weights H x) {f : ℕ} (hf : 0 < f)
    (hc : ∀ i, x (i+f) - x i ∈ H 2) {i j : ℕ} (h : i ≡ j [MOD f]) :
    x i - x j ∈ H 2 := by
  have he (i : ℕ) : x i - x (i%f) ∈ H 2 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hi : i < f
      · rw [Nat.mod_eq_of_lt hi,sub_self]
        exact (H _).zero_mem
      have hh := (H _).add_mem (hc (i-f)) (ih (i-f) (by omega))
      rw [sub_add_sub_cancel,Nat.sub_add_cancel (by omega),← Nat.mod_eq_sub_mod (by omega : f ≤ i)] at hh
      exact hh
  have hu := (H _).sub_mem (he i) (he j)
  rw [show i%f=j%f from h,sub_sub_sub_cancel_right] at hu
  exact hu

theorem orbit_step (g : Weights H x) (u : A) {f : ℕ} (hu : u-1 ∈ H 1)
    (hs : ∀ i, u*x (i+f)=x i*u) (i : ℕ) : x (i+f)-x i ∈ H 2 := by
  have he := (H 2).sub_mem (g.mul (g.letters i) hu) (g.mul hu (g.letters (i+f)))
  rw [mul_sub,sub_mul,one_mul,mul_one,hs,sub_sub_sub_cancel_left] at he
  exact he

def back (B i k : ℕ) :=
  B + 7 - chartStart i - k

def seven (x : ℕ → A) (B f i k : ℕ) := x (back B i (k % f))

theorem seven_weight (g : Weights H x) (B f i : ℕ) : Weights H (seven x B f i) :=
  ⟨g.unit,g.anti,g.mul,fun _ => g.letters _⟩

theorem rotate_tangent (g : Weights H x) {B f i : ℕ} (hB : 32 ≤ B) (hf : f = 8 ∨ f = 10)
    (_hi : i < 15) (hc : ∀ i, x (i+f) - x i ∈ H 2) :
    Tangent H (seven x B f i) (flipAt x B) f i := by
  intro a ha _
  have hs : chartStart i ≤ 16 := min_le_left _ _
  unfold flipAt seven back index
  apply orbit g (by omega : 0 < f) hc
  rw [Nat.ModEq]
  rcases hf with rfl | rfl <;> omega

variable [CharP A 2]

theorem seven_square (g : Weights H x) {B L f i : ℕ} (hL : 10 ≤ L) (hB : L+60 ≤ B)
    (hf : 0 < f) (hf' : f ≤ 10) (_hi : i < 15)
    (h : ∀ k, atScale (Weights.shiftLetters x k) L 0 2 = 0)
    (k : ℕ) : seven x B f i k * seven x B f i k ∈ H 3 := by
  have hj : chartStart i ≤ 16 := min_le_left _ _
  have hk := Nat.mod_lt k hf
  exact tangent_square g hL (B:=back B i (k%f)) (by dsimp only [back]; omega) (h _)

theorem in_target (g : Weights H x) {B L f : ℕ} (hL : 10 ≤ L) (hB : L+60 ≤ B)
    (hf : f = 8 ∨ f = 10) (hp : ∀ i, x (i+f)-x i ∈ H 2)
    (hs : ∀ k, atScale (Weights.shiftLetters x k) L 0 2 = 0)
    {c : Certificate} {q : Identity} (hc : q.check rules = true) (h : valid c q f = true) :
    evaluate (flipAt x B) q.head - terms (seven x B f q.tag) q c ∈
      H (q.start-degree q.tag+1) := by
  have hi : q.tag < 15 := by
    simp only [Identity.check,Bool.and_eq_true,decide_eq_true_eq] at hc
    exact hc.1.1.1.2.2.1
  exact initial (seven_weight g B f q.tag) (seven_square g hL hB (by omega) (by omega) hi hs)
    (rotate_tangent g (by omega) hf hi hp) hc h

end UnitDistance.BinaryTower.DirectCode.Symbols
