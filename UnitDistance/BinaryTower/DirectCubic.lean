module

public import UnitDistance.BinaryTower.DirectSymbolValue
public import UnitDistance.BinaryTower.JetThree
public import UnitDistance.BinaryTower.DirectJetLaw

@[expose] public section

/-!
# Separating the thirteen cubic Lie elements

Two pairs have equal unordered support. We separate them by reading one
ordered word in each Lie element. On the consecutive triples the choice
of word must also avoid the four translates of the degree-three relation.
The one finite calculation for each residue degree applies to all rotations.
-/

namespace UnitDistance.BinaryTower.DirectGrowth.Jet.Cubic
open GroupAugmentation DirectCode.Symbols
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 12000

def a (i : Fin 13) := ((factor (28+i.val))[0]?).getD 0
def b (i : Fin 13) := ((factor (28+i.val))[1]?).getD 0
def c (i : Fin 13) := ((factor (28+i.val))[2]?).getD 0

theorem shape : ∀ i : Fin 13, factor (28+i.val) = [a i,b i,c i] := by decide +kernel

def flip (i : Fin 13) : Bool := decide (i.val = 5 ∨ i.val = 6 ∨ i.val = 12)
def s (i : Fin 13) := if flip i then c i else b i
def t (i : Fin 13) := if flip i then b i else c i

def rot (f r j : ℕ) := (r + f - j%f)%f

def safe (f : ℕ) : Prop := ∀ r : Fin f, ∀ i : Fin 13,
  TripleOK f (rot f r (a i)) (rot f r (s i)) (rot f r (t i))

instance (f : ℕ) : Decidable (safe f) := by unfold safe; infer_instance

theorem safe8 : safe 8 := by decide +kernel
theorem safe10 : safe 10 := by decide +kernel

def Hit (f : ℕ) (i : Fin 13) (x y z : ℕ) : Prop :=
  a i%f = x%f ∧ s i%f = y%f ∧ t i%f = z%f

instance (f : ℕ) (i : Fin 13) (x y z : ℕ) : Decidable (Hit f i x y z) := by
  unfold Hit; infer_instance

def separates (f : ℕ) : Prop := ∀ i j : Fin 13,
  (Hit f i (a j) (b j) (c j) ↔ i = j ∧ flip i = false) ∧
  (Hit f i (a j) (c j) (b j) ↔ i = j ∧ flip i = true) ∧
  ¬ Hit f i (b j) (c j) (a j) ∧ ¬ Hit f i (c j) (b j) (a j)

instance (f : ℕ) : Decidable (separates f) := by unfold separates; infer_instance

theorem separates8 : separates 8 := by decide +kernel
theorem separates10 : separates 10 := by decide +kernel

variable {f n : ℕ}

theorem oriented (hf : f = 8 ∨ f = 10) (hn : f ≤ n) (i : Fin 13) :
    TripleOK f (n-a i%f) (n-s i%f) (n-t i%f) := by
  have hu : safe f := by rcases hf with rfl | rfl; exact safe8; exact safe10
  have hv := hu ⟨n%f, Nat.mod_lt n (by omega)⟩ i
  have he (x : ℕ) : rot f (n%f) x % f = (n-x%f)%f := by
    unfold rot
    rcases hf with rfl | rfl <;> omega
  unfold TripleOK at hv ⊢
  simpa only [he] using hv

theorem eqv (hf : f = 8 ∨ f = 10) (hn : f ≤ n) (x y : ℕ) :
    (n-x%f)%f = (n-y%f)%f ↔ x%f = y%f := by
  rcases hf with rfl | rfl <;> omega

variable {K G : Type} [Field K] [Group G] {x : ℕ → A K G}

theorem read (h : Three x f) (hf : f = 8 ∨ f = 10) (hn : f ≤ n) (i : Fin 13) :
    ∃ l : A K G →ₗ[K] K, power K G 4 ≤ LinearMap.ker l ∧
      ∀ j : Fin 13, l (lie (fun u => x (n-u%f)) (factor (28+j.val))) =
        if i = j then 1 else 0 := by
  have hu : separates f := by rcases hf with rfl | rfl; exact separates8; exact separates10
  obtain ⟨l,hl,he⟩ := h _ _ _ (oriented hf hn i)
  let L := if flip i then -l else l
  refine ⟨L,?_,fun j => ?_⟩
  · intro y hy
    have hz := LinearMap.mem_ker.mp (hl hy)
    rw [LinearMap.mem_ker]
    dsimp only [L]
    split <;> simp [hz]
  have hh (p q r : ℕ) : l (x (n-p%f) * x (n-q%f) * x (n-r%f)) =
      if Hit f i p q r then 1 else 0 := by
    rw [he]
    simp only [eqv hf hn, Hit]
    split_ifs <;> simp_all only [zero_mul, mul_zero, one_mul] <;> tauto
  have hv : l (lie (fun u => x (n-u%f)) (factor (28+j.val))) =
      if i = j then (if flip i then -1 else 1) else 0 := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hu i j
    simp only [shape,lie,mul_sub,sub_mul,← mul_assoc,map_sub,hh,ite_eq_right h₃,ite_eq_right h₄]
    simp only [h₁,h₂]
    by_cases hij : i = j <;> cases flip i <;> simp [hij]
  cases hflip : flip i <;> simp [L,hflip,hv]
  split <;> simp

end UnitDistance.BinaryTower.DirectGrowth.Jet.Cubic
