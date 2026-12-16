module

public import UnitDistance.Octic.Short.Hilbert

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! # The exact dependency saving from four independent tame directions -/

noncomputable section
namespace UnitDistance.Octic.Short

variable {P : Type} [Group P]

structure Four (P : Type) [Group P] where
  x : Fin 4 → P
  p : Fin 4 → Probe P 1
  read : ∀ i j, (p i).φ (letter (x j)) = if i=j then 1 else 0

namespace Four
variable (s : Four P)

def K₁ := (Graded.full P).annihilator (letter_one (s.x 0))
def K₂ := s.K₁.annihilator (letter_one (s.x 1))
def K₃ := s.K₂.annihilator (letter_one (s.x 2))
def common := s.K₃.annihilator (letter_one (s.x 3))

theorem common_mem (n : ℕ) {a : R P} (ha : a ∈ Fil P n)
    (h : ∀ i, a * letter (s.x i) ∈ Fil P (n+2)) : a ∈ s.common.sub n :=
  ⟨⟨⟨⟨ha,h 0⟩, h 1⟩, h 2⟩, h 3⟩

private theorem stable₁ (i : Fin 4) (hi : 0 < i) : (s.p i).stable s.K₁ :=
  (s.p i).stable_ann (s.p i).full le_rfl _ ((s.read i 0).trans (if_neg hi.ne'))

private theorem stable₂ (i : Fin 4) (hi : 1 < i) : (s.p i).stable s.K₂ :=
  (s.p i).stable_ann (s.stable₁ i (by omega)) le_rfl _ ((s.read i 1).trans (if_neg hi.ne'))

private theorem stable₃ : (s.p 3).stable s.K₃ :=
  (s.p 3).stable_ann (s.stable₂ 3 (by decide)) le_rfl _ ((s.read 3 2).trans (if_neg (by decide)))

variable [FiniteDimensional K (R P)] {N : ℕ} (hN : Fil P N = ⊥) {t : ℝ} (ht : 0 ≤ t)

include hN ht in
theorem common_bound : s.common.H N t ≤ (t/(1+t))^4 * (Graded.full P).H N t := by
  have eq (i : Fin 4) : (s.p i).φ (letter (s.x i)) = 1 := by rw [s.read,if_pos rfl]
  have h₁ := Probe.ann_bound hN ht (s.p 0) (s.p 0).full le_rfl (letter_one (s.x 0)) (eq 0)
  have h₂ := Probe.ann_bound hN ht (s.p 1) (s.stable₁ 1 (by decide)) le_rfl
    (letter_one (s.x 1)) (eq 1)
  have h₃ := Probe.ann_bound hN ht (s.p 2) (s.stable₂ 2 (by decide)) le_rfl
    (letter_one (s.x 2)) (eq 2)
  have h₄ := Probe.ann_bound hN ht (s.p 3) s.stable₃ le_rfl (letter_one (s.x 3)) (eq 3)
  simp only [pow_one] at h₁ h₂ h₃ h₄
  have hm {a b : ℝ} (h : a ≤ b) := mul_le_mul_of_nonneg_left h
    (show 0 ≤ t/(1+t) by positivity)
  have he := h₄.trans (hm (h₃.trans (hm (h₂.trans (hm h₁)))))
  refine he.trans (le_of_eq ?_)
  ring

/-- Fraction of the degree-two multiples detected on the tame projection. -/
theorem saving (N : ℕ) (hN : Fil P N = ⊥) (t : ℝ) (ht : 0 ≤ t) :
    t^2 * (1-(t/(1+t))^4) * (Graded.full P).H N t ≤
    t^2 * ((Graded.full P).H N t - s.common.H N t) := by
  rw [mul_assoc,sub_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (sub_le_sub le_rfl (s.common_bound hN ht)) (by positivity)

end Four
end UnitDistance.Octic.Short
