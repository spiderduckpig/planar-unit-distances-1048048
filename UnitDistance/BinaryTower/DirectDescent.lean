module

public import UnitDistance.BinaryTower.DirectInvariant

@[expose] public section

/-! An explicit integral Hilbert 90 argument kills all two-torsion in the ideal class group. -/
namespace UnitDistance.BinaryTower.Direct
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open NumberField Polynomial
noncomputable section

namespace Descent

theorem correct_unit {x : 𝓞 B} {b : 𝓞 A} (hx : x ≠ 0)
    (u : (𝓞 A)ˣ) (h : RingOfIntegers.norm A x * u.val = b^2) :
    ∃ v, down v = u := by
  let x' := algebraMap (𝓞 B) B x
  let b' := algebraMap (𝓞 A) A b
  have hx' : x' ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 B) B)).mpr hx
  have e : Algebra.norm A x' * algebraMap (𝓞 A) A u.val = b'^2 := by
    have hh := congrArg (algebraMap (𝓞 A) A) h
    rw [map_mul,map_pow] at hh
    exact hh
  apply integral_norm (x:=algebraMap A B b' / x')
  have hne : Algebra.norm A x' ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx'
  apply mul_left_cancel₀ hne
  have hm : x' * (algebraMap A B b' / x') = algebraMap A B b' :=
    mul_div_cancel₀ (algebraMap A B b') hx'
  rw [← map_mul,hm,Algebra.norm_algebraMap,degree_relB,e]

theorem adjust {I : Ideal (𝓞 B)} (h0 : I ≠ 0) (hp : Submodule.IsPrincipal (I^2))
    {b : 𝓞 A} (hb : nrm I = Ideal.span {b}) :
    ∃ x : 𝓞 B, I^2 = Ideal.span {x} ∧ x*c x = i b ^ 2 := by
  obtain ⟨⟨x,hx⟩⟩ := hp
  change I^2 = Ideal.span {x} at hx
  have hx' : x ≠ 0 := by
    intro hz
    apply pow_ne_zero 2 h0
    rw [hx,hz,Ideal.span_singleton_zero]
    rfl
  have h := congrArg nrm hx
  rw [map_pow,hb,Ideal.span_singleton_pow,nrm_span] at h
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp h.symm
  obtain ⟨v,hv⟩ := correct_unit hx' u hu
  refine ⟨x*v.val,?_,?_⟩
  · rw [Ideal.span_singleton_mul_right_unit v.isUnit,hx]
  · have he : RingOfIntegers.norm A (x*v.val) = b^2 := by
      rw [map_mul]
      change RingOfIntegers.norm A x * (down v).val = _
      rwa [hv]
    rw [← norm_mul,he,map_pow]

theorem generator90 {x : 𝓞 B} {b : 𝓞 A} (h : x*c x = i b ^ 2) :
    ∃ y : 𝓞 B, y ≠ 0 ∧ x*c y = i b*y := by
  by_cases he : x+i b = 0
  · exact ⟨r,rad_ne,by rw [c_r,eq_neg_of_add_eq_zero_left he,neg_mul_neg]⟩
  refine ⟨x+i b,he,?_⟩
  have hb : c (i b) = i b := c.commutes b
  rw [map_add,hb,mul_add,h]
  ring

theorem principal_square {I : Ideal (𝓞 B)} (h0 : I ≠ 0)
    (hp : Submodule.IsPrincipal (I^2)) : Submodule.IsPrincipal I := by
  let b := Submodule.IsPrincipal.generator (nrm I)
  have hb : nrm I = Ideal.span {b} := (Ideal.span_singleton_generator _).symm
  have hi : I * I.map c = Ideal.span {i b} := by
    rw [norm_pair I h0,hb,Ideal.map_span,Set.image_singleton]
  obtain ⟨x,hx,h⟩ := adjust h0 hp hb
  obtain ⟨y,hy,he⟩ := generator90 h
  let J := I * Ideal.span {c y}
  have hj : J = I.map c * Ideal.span {y} := by
    apply mul_left_cancel₀ h0
    unfold J
    rw [← mul_assoc,← sq,hx,← mul_assoc,hi,Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_mul_span_singleton,he]
  have hz : c y ≠ 0 := (map_ne_zero_iff _ c.injective).mpr hy
  have hj' : J ≠ 0 := mul_ne_zero h0 (Ideal.span_singleton_eq_bot.not.mpr hz)
  have hc : J.map c = J := by
    unfold J at *
    rw [Ideal.map_mul,Ideal.map_span,Set.image_singleton,invol,hj]
  have hp' := invariant J hj' (fun z hz => hc ▸ Ideal.mem_map_of_mem c hz)
  obtain ⟨⟨a,ha⟩⟩ := hp'
  exact cancel hz (a:=a) ha

end Descent

end

end UnitDistance.BinaryTower.Direct
