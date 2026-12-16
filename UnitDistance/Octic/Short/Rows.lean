module

public import UnitDistance.Octic.Short.Sparse

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-! # The explicit cubic, pure and mixed tuples in the filtered source -/

noncomputable section
namespace UnitDistance.Octic.Short.Blocks
open GroupAugmentation
variable {P : Type} [Group P] (g : Letters → P) (w : Words)

local notation "a" => A₀ g w
local notation "b" => B₀ g w
local notation "c" => C₀ g w
local notation "f" => F₀ g w
local notation "r" => R₀ g w

def cubic : Rows P := sparse (b*a) (a*b) (a*c) 0 0
def pureRow : Rows P := sparse 0 0 0 (f*f*f) (r*r*r)
def mixed : Rows P :=
  sparse (f*f*a+b*(f*f)) (r*r*b+a*(r*r)) (f*f*c) (b*a*f) (a*b*r)

structure Data : Prop where
  ids : Identities a b c f r
  lin : ∀ i, dA g w i + dB g w i + dC g w i ∈ Fil P 1
  frob : ∀ i, dF g w i + dR g w i ∈ Fil P 1

variable [Finite P] (s : Data g w)
include s

theorem cubic_mem : cubic g w ∈ extras g w 2 := by
  have hz := mul_mem_add K P s.ids.a1 s.ids.c1
  apply sparse_extra
  · refine sparse_source g w 2 (mul_mem_add K P s.ids.b1 s.ids.a1)
      (mul_mem_add K P s.ids.a1 s.ids.b1) hz (Submodule.zero_mem _) (Submodule.zero_mem _)
      ?_ ?_ ?_
    · rw [zero_mul,add_zero,mul_assoc,s.ids.aa,mul_zero]
    · rw [zero_mul,add_zero,mul_assoc,s.ids.bb,mul_zero]
    · rw [mul_assoc,s.ids.cc,mul_zero]
  · exact fun i => Cong.sum_three (s.ids.commute.symm.trans s.ids.ac) s.ids.ac hz (s.lin i)
  · intro i
    simp

theorem pure_mem : pureRow g w ∈ extras g w 3 := by
  have hu := mul_mem_add K P (mul_mem_add K P s.ids.f1 s.ids.f1) s.ids.f1
  have hv := mul_mem_add K P (mul_mem_add K P s.ids.r1 s.ids.r1) s.ids.r1
  apply sparse_extra
  · refine sparse_source g w 3 (Submodule.zero_mem _) (Submodule.zero_mem _)
      (Submodule.zero_mem _) hu hv ?_ ?_ ?_
    · rw [zero_mul,zero_add,mul_assoc (f*f),s.ids.ff]
    · rw [zero_mul,zero_add,mul_assoc (r*r),s.ids.rr]
    · rw [zero_mul]
  · intro i
    simp
  · exact fun i => Cong.sum_two s.ids.f_cube hv (s.frob i)

theorem mixed_mem : mixed g w ∈ extras g w 3 := by
  have hz := mul_mem_add K P (mul_mem_add K P s.ids.f1 s.ids.f1) s.ids.c1
  have hv := mul_mem_add K P (mul_mem_add K P s.ids.a1 s.ids.b1) s.ids.r1
  apply sparse_extra
  · refine sparse_source g w 3 (s.ids.w₁.mem_of_right hz) (s.ids.w₂.mem_of_right hz)
      hz (s.ids.w₃.mem_of_right hv) hv s.ids.mixed_zero.1 s.ids.mixed_zero.2 ?_
    rw [mul_assoc (f*f),s.ids.cc,mul_zero]
  · exact fun i => Cong.sum_three s.ids.w₁ s.ids.w₂ hz (s.lin i)
  · exact fun i => Cong.sum_two s.ids.w₃ hv (s.frob i)

theorem leading (pa pc pf : Probe P 1) (ha : pa.φ a = 1) (hac : pa.φ c = 0)
    (hc : pc.φ c = 1) (hca : pc.φ a = 0) (hf : pf.φ f = 1)
    (hff : letter ((gf g w)^2) ∉ Fil P 3) : Nonempty (Leading g w) := by
  let z : Three P := ⟨ga g w,gc g w,gf g w,pa,pc,pf,ha,hac,hca,hc,hf,hff,s.ids.aca⟩
  refine from_rows g w z _ _ _ (cubic_mem g w s) (pure_mem g w s) (mixed_mem g w s)
    rfl ?_ rfl ?_
  · change f*f*c = letter ((gf g w)^2) * c
    rw [← letter_square]
  · change f*f*f = letter ((gf g w)^2) * f
    rw [← letter_square]

end UnitDistance.Octic.Short.Blocks
