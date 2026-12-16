module

public import UnitDistance.BinaryTower.DirectCubic
public import UnitDistance.BinaryTower.JetFour

@[expose] public section

/-! For the right-normed commutator on (a,b,c,d) read (c,d,b,a).
For a bracket square read (a,b,a,b). In either case the chosen word
has coefficient +1 and occurs in no other expansion. Its rotations
avoid all translates of labels of degrees two through four. -/

namespace UnitDistance.BinaryTower.DirectGrowth.Jet.Quartic
open GroupAugmentation DirectCode.Symbols
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 12000

def a (i : Fin 14) := ((factor (41+i.val))[0]?).getD 0
def b (i : Fin 14) := ((factor (41+i.val))[1]?).getD 0
def c (i : Fin 14) := ((factor (41+i.val))[2]?).getD 0
def d (i : Fin 14) := ((factor (41+i.val))[3]?).getD 0

theorem shape : ∀ i : Fin 14, factor (41+i.val) = [a i,b i,c i,d i] := by decide +kernel

def sq (i : Fin 14) := squareCode [a i,b i,c i,d i]
def fst (i : Fin 14) := if sq i then a i else c i
def snd (i : Fin 14) := if sq i then b i else d i
def trd (i : Fin 14) := if sq i then a i else b i
def last (i : Fin 14) := if sq i then b i else a i

open Cubic (rot)

def safe (f : ℕ) : Prop := ∀ r : Fin f, ∀ i : Fin 14,
  QuadOK f (rot f r (fst i)) (rot f r (snd i)) (rot f r (trd i)) (rot f r (last i))

instance (f : ℕ) : Decidable (safe f) := by unfold safe; infer_instance

theorem safe8 : safe 8 := by decide +kernel
theorem safe10 : safe 10 := by decide +kernel

def Hit (f : ℕ) (i : Fin 14) (p q r s : ℕ) : Prop :=
  fst i%f = p%f ∧ snd i%f = q%f ∧ trd i%f = r%f ∧ last i%f = s%f

instance (f : ℕ) (i : Fin 14) (p q r s : ℕ) : Decidable (Hit f i p q r s) := by
  unfold Hit; infer_instance

def separates (f : ℕ) : Prop := ∀ i j : Fin 14,
  (squareCode [a j,b j,c j,d j] = true →
    (Hit f i (a j) (b j) (a j) (b j) ↔ i = j) ∧
    ¬ Hit f i (a j) (b j) (b j) (a j) ∧ ¬ Hit f i (b j) (a j) (a j) (b j) ∧
    ¬ Hit f i (b j) (a j) (b j) (a j)) ∧
  (squareCode [a j,b j,c j,d j] ≠ true →
    (Hit f i (c j) (d j) (b j) (a j) ↔ i = j) ∧
    ¬ Hit f i (a j) (b j) (c j) (d j) ∧ ¬ Hit f i (a j) (b j) (d j) (c j) ∧
    ¬ Hit f i (a j) (c j) (d j) (b j) ∧ ¬ Hit f i (a j) (d j) (c j) (b j) ∧
    ¬ Hit f i (b j) (c j) (d j) (a j) ∧ ¬ Hit f i (b j) (d j) (c j) (a j) ∧
    ¬ Hit f i (d j) (c j) (b j) (a j))

instance (f : ℕ) : Decidable (separates f) := by unfold separates; infer_instance

theorem separates8 : separates 8 := by decide +kernel
theorem separates10 : separates 10 := by decide +kernel

variable {f n : ℕ}

theorem oriented (hf : f = 8 ∨ f = 10) (hn : f ≤ n) (i : Fin 14) :
    QuadOK f (n-fst i%f) (n-snd i%f) (n-trd i%f) (n-last i%f) := by
  have hu : safe f := by rcases hf with rfl | rfl; exact safe8; exact safe10
  have hv := hu ⟨n%f, Nat.mod_lt n (by omega)⟩ i
  have he (x : ℕ) : rot f (n%f) x % f = (n-x%f)%f := by
    unfold rot
    rcases hf with rfl | rfl <;> omega
  unfold QuadOK at hv ⊢
  simpa only [he] using hv

variable {K G : Type} [Field K] [Group G] {x : ℕ → A K G}

theorem read (h : Four x f) (hf : f = 8 ∨ f = 10) (hn : f ≤ n) (i : Fin 14) :
    ∃ l : A K G →ₗ[K] K, power K G 5 ≤ LinearMap.ker l ∧
      ∀ j : Fin 14, l (atomLie (fun u => x (n-u%f)) (factor (41+j.val))) =
        if i = j then 1 else 0 := by
  have hu : separates f := by rcases hf with rfl | rfl; exact separates8; exact separates10
  obtain ⟨l,hl,he⟩ := h _ _ _ _ (oriented hf hn i)
  refine ⟨l,hl,fun j => ?_⟩
  have hh (p q r s : ℕ) :
      l (x (n-p%f) * x (n-q%f) * x (n-r%f) * x (n-s%f)) =
      if Hit f i p q r s then 1 else 0 := by
    rw [he]
    simp only [Cubic.eqv hf hn,Hit]
    split_ifs <;> simp_all only [zero_mul,mul_zero,one_mul] <;> tauto
  rw [shape,atomLie]
  by_cases hs : squareCode [a j,b j,c j,d j] = true
  · rw [if_pos hs]
    obtain ⟨h₁,h₂,h₃,h₄⟩ := (hu i j).1 hs
    rw [show [a j,b j,c j,d j].take 2 = [a j,b j] by rfl]
    simp only [lie,mul_sub,sub_mul,← mul_assoc,map_sub,hh,ite_eq_right h₂,
      ite_eq_right h₃,ite_eq_right h₄,h₁,sub_zero]
  · rw [if_neg hs]
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := (hu i j).2 hs
    simp only [lie,mul_sub,sub_mul,← mul_assoc,map_sub,hh,ite_eq_right h₂,
      ite_eq_right h₃,ite_eq_right h₄,ite_eq_right h₅,ite_eq_right h₆,ite_eq_right h₇,
      ite_eq_right h₈,h₁,sub_zero,zero_sub,neg_neg] <;> simp

end UnitDistance.BinaryTower.DirectGrowth.Jet.Quartic
