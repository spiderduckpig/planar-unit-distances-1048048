module

public import UnitDistance.Octic.Short.Hilbert

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# The three graded dependencies

We count the two projections to the factor at 7 together. Right
multiplication by the first inertia letter kills the cubic projection.
It keeps enough of the mixed projection to give the required bound.
The pure fourth-power projection is counted in the first dyadic factor.
-/

noncomputable section
namespace UnitDistance.Octic.Short
open GroupAugmentation

variable {P : Type} [Group P]

theorem doubled (x : R P) : x+x=0 := by
  ext
  simp [CharTwo.add_self_eq_zero]

theorem neg_eq (x : R P) : -x=x := neg_eq_iff_add_eq_zero.mpr (doubled x)

theorem letter_square (g : P) : letter g * letter g = letter (g^2) := by
  unfold letter
  rw [show (delta K g - 1) * (delta K g - 1) =
    delta K g * delta K g - (delta K g + delta K g) + 1 by noncomm_ring]
  rw [doubled,sub_zero,pow_two,delta_mul,sub_eq_add_neg,neg_eq]

theorem letter_two (g : P) : letter (g^2) ∈ Fil P 2 := by
  rw [← letter_square]
  exact mul_mem_add K P (letter_one g) (letter_one g)

structure Three (P : Type) [Group P] where
  a : P
  c : P
  f : P
  pa : Probe P 1
  pc : Probe P 1
  pf : Probe P 1
  aa : pa.φ (letter a) = 1
  ac : pa.φ (letter c) = 0
  ca : pc.φ (letter a) = 0
  cc : pc.φ (letter c) = 1
  ff : pf.φ (letter f) = 1
  detects : letter (f^2) ∉ Fil P 3
  aca : letter a * letter c * letter a ∈ Fil P 4

namespace Three

variable (s : Three P)

def sq := (Graded.full P).times (letter_two s.f)
def U := ((Graded.full P).times (letter_one s.a)).times (letter_one s.c)
def W := s.sq.times (letter_one s.c)
def V := s.sq.times (letter_one s.f)
def both := s.U.join s.W

set_option maxHeartbeats 650000 in
theorem kill_U (n : ℕ) (x : R P) (hx : x ∈ s.U.sub n) :
    x * letter s.a ∈ Fil P (n+1+1) := by
  let B := (Graded.full P).times (letter_one s.a)
  have haux (n : ℕ) (y : R P) (hy : y ∈ B.sub n) :
      y * letter s.c * letter s.a ∈ Fil P (n+3) := by
    cases n with
    | zero =>
      rw [Graded.times_low _ _ 0 (by decide)] at hy
      exact mul_mem_add K P (m := 2) (n := 1) (mul_mem_add K P hy (letter_one s.c)) (letter_one s.a)
    | succ n =>
      rw [Graded.times_sub] at hy
      obtain ⟨_,⟨u,hu,rfl⟩,v,hv,rfl⟩ := Submodule.mem_sup.mp hy
      rw [rightMul_apply,add_mul,add_mul, mul_assoc u, mul_assoc u]
      refine Submodule.add_mem _ ?_ ?_
      · exact mul_mem_add K P (m := n) (n := 4) (show u ∈ Fil P n from hu) s.aca
      · exact mul_mem_add K P (m := n+3) (n := 1) (mul_mem_add K P (m := n+2) (n := 1) hv (letter_one s.c)) (letter_one s.a)
  change x ∈ (B.times (letter_one s.c)).sub n at hx
  cases n with
  | zero =>
    rw [Graded.times_low _ _ 0 (by decide)] at hx
    exact mul_mem_add K P (m := 1) (n := 1) hx (letter_one s.a)
  | succ n =>
    rw [Graded.times_sub] at hx
    obtain ⟨_,⟨u,hu,rfl⟩,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    rw [rightMul_apply,add_mul]
    exact Submodule.add_mem _ (haux n u hu) (mul_mem_add K P (m := n+2) (n := 1) hv (letter_one s.a))

theorem sq_stable (p : Probe P 1) : p.stable s.sq :=
  p.stable_times p.full (by decide : 1 ≤ 2) (letter_two s.f)
    (p.zero_lt (by decide : 1 < 2) (letter_two s.f))

variable [FiniteDimensional K (R P)] {N : ℕ} (hN : Fil P N = ⊥) {t : ℝ} (ht : 0 ≤ t)
include hN ht

theorem sq_bound : (t^2/(1+t^2)) * (Graded.full P).H N t ≤ s.sq.H N t := by
  obtain ⟨φ,hφ,h⟩ := Contract.dual_of_notMem s.detects
  let p : Probe P 2 := ⟨φ,hφ⟩
  exact Probe.times_bound hN ht p p.full (by decide : 1 ≤ 2) (letter_two s.f) h

theorem U_bound : (t/(1+t))^2 * (Graded.full P).H N t ≤ s.U.H N t := by
  have ha := Probe.times_bound hN ht s.pa s.pa.full le_rfl (letter_one s.a) s.aa
  have hc := Probe.times_bound hN ht s.pc
    (s.pc.stable_times s.pc.full le_rfl (letter_one s.a) s.ca) le_rfl (letter_one s.c) s.cc
  simp only [pow_one] at ha hc
  rw [pow_two,mul_assoc]
  exact (mul_le_mul_of_nonneg_left ha (by positivity)).trans hc

theorem V_bound :
    (t/(1+t)) * ((t^2/(1+t^2)) * (Graded.full P).H N t) ≤ s.V.H N t := by
  have hf := Probe.times_bound hN ht s.pf (s.sq_stable s.pf) le_rfl (letter_one s.f) s.ff
  rw [pow_one] at hf
  exact (mul_le_mul_of_nonneg_left (s.sq_bound hN ht) (by positivity)).trans hf

theorem Wa_bound :
    (t/(1+t))^2 * ((t^2/(1+t^2)) * (Graded.full P).H N t) ≤
      (s.W.times (letter_one s.a)).H N t := by
  have hc := Probe.times_bound hN ht s.pc (s.sq_stable s.pc) le_rfl (letter_one s.c) s.cc
  have ha := Probe.times_bound hN ht s.pa
    (s.pa.stable_times (s.sq_stable s.pa) le_rfl (letter_one s.c) s.ac)
    le_rfl (letter_one s.a) s.aa
  simp only [pow_one] at ha hc
  have h := (mul_le_mul_of_nonneg_left (s.sq_bound hN ht)
    (show 0 ≤ t/(1+t) by positivity)).trans hc
  rw [pow_two,mul_assoc]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans ha

def fraction (t : ℝ) : ℝ :=
  t^3/(1+t)^2 + t^4/((1+t)*(1+t^2)) + t^4/((1+t)^2*(1+t^2))

theorem saving :
    fraction t * (Graded.full P).H N t ≤ t * (s.both.H N t + s.V.H N t) := by
  have h := Graded.join_bound hN ht s.U s.W (letter_one s.a) s.kill_U
  rw [pow_one] at h
  have h₁ := mul_le_mul_of_nonneg_left (s.U_bound hN ht) ht
  have h₂ := mul_le_mul_of_nonneg_left (s.V_bound hN ht) ht
  have h₃ := s.Wa_bound hN ht
  have he : fraction t = t * (t/(1+t))^2 + t * (t/(1+t)) * (t^2/(1+t^2)) +
      (t/(1+t))^2 * (t^2/(1+t^2)) := by
    unfold fraction
    field_simp
  rw [he,both]
  linarith

end Three
end UnitDistance.Octic.Short
