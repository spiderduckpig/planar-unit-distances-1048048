module

public import UnitDistance.BinaryTower.DirectIdeal

@[expose] public section

/-! No unit square class of A collapses in the quadratic extension. -/
namespace UnitDistance.BinaryTower.Direct
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open NumberField Polynomial
noncomputable section

open Descent

namespace Square

theorem odd_radical (a : (𝓞 A)ˣ) {x : 𝓞 A} (hx : x^2 = delta.ev root * a.val) : False := by
  have hs : (Ideal.span {x}).absNorm ^ 2 = 343 := by
    rw [← map_pow,Ideal.span_singleton_pow,hx,Ideal.span_singleton_mul_right_unit a.isUnit]
    exact size_delta
  rcases le_or_gt (Ideal.span {x}).absNorm 18 with h|h
  · have := Nat.pow_le_pow_left h 2
    omega
  · have := Nat.pow_le_pow_left (show 19 ≤ (Ideal.span {x}).absNorm by omega) 2
    omega

theorem up_square {a : (𝓞 A)ˣ} (h : IsSquare (up a)) : IsSquare a := by
  obtain ⟨v,hv⟩ := h
  have hv' : v.val ^ 2 = i a.val := by
    rw [sq]
    exact congrArg Units.val hv.symm
  have hc : (c v.val)^2 = v.val^2 := by rw [← map_pow,hv',c.commutes]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc with h|h
  · obtain ⟨x,hx⟩ := fixed h
    have he : x*x = a.val := by
      apply FaithfulSMul.algebraMap_injective (𝓞 A) (𝓞 B)
      rw [map_mul,hx,← sq,hv']
    have hu : IsUnit x := isUnit_of_mul_isUnit_left (y:=x) (he.symm ▸ a.isUnit)
    exact ⟨hu.unit,Units.ext he.symm⟩
  · obtain ⟨x,hx⟩ := fixed (x:=r*v.val) (by rw [map_mul,c_r,h,neg_mul_neg])
    exfalso
    apply odd_radical a (x:=x)
    apply FaithfulSMul.algebraMap_injective (𝓞 A) (𝓞 B)
    rw [map_pow,hx,mul_pow,hv',r,integral_sqrt,map_mul]

theorem kill_sq {K : Type} [Field K] {a : (𝓞 K)ˣ} (ha : IsSquare a) :
    project K a = 1 := by
  obtain ⟨b,rfl⟩ := ha
  rw [map_mul,sq_project]

theorem up_inj {a b : (𝓞 A)ˣ} (h : project B (up a) = project B (up b)) :
    project A a = project A b := by
  rw [← div_eq_one,← _root_.map_div (project A)]
  apply kill_sq
  apply up_square
  apply square
  rw [_root_.map_div,_root_.map_div,h,div_self']

theorem down_eq {x y : (𝓞 B)ˣ} (h : project B x = project B y) :
    project A (down x) = project A (down y) := by
  have hs : IsSquare (x/y) := square B (by rw [_root_.map_div,h,div_self'])
  rw [← div_eq_one,← _root_.map_div (project A),← _root_.map_div down]
  exact kill_sq (hs.map down)

end Square

end

end UnitDistance.BinaryTower.Direct
