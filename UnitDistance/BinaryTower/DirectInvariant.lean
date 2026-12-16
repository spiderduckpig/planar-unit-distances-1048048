module

public import UnitDistance.BinaryTower.DirectIdeal

@[expose] public section

/-! Invariant ideals are principal by two trace identities and the prime norm of the radical. -/
namespace UnitDistance.BinaryTower.Direct
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open NumberField Polynomial
noncomputable section

namespace Descent
open Submodule.IsPrincipal

theorem rad_norm : nrm (Ideal.span {r}) = primeOf delta := by
  rw [nrm_span,norm_r,Ideal.span_singleton_neg]
  rfl

theorem rad_nonzero : (Ideal.span {r} : Ideal (𝓞 B)) ≠ 0 := by
  intro h
  have e := rad_norm
  rw [h,map_zero] at e
  have ht := size_delta
  rw [← e,map_zero] at ht
  contradiction

theorem rad_ne : r ≠ 0 := by
  intro h
  exact rad_nonzero (by rw [h,Ideal.span_singleton_zero]; rfl)

theorem top_of_norm {D : Ideal (𝓞 B)} (h : IsUnit (nrm D)) : D = ⊤ := by
  apply Ideal.absNorm_eq_one_iff.mp
  rw [← nrm_abs,Ideal.isUnit_iff.mp h,Ideal.absNorm_top]

theorem rad_factor {D K : Ideal (𝓞 B)} (h : Ideal.span {r} = D*K) :
    D = ⊤ ∨ D = Ideal.span {r} := by
  have hn : Prime (primeOf delta) :=
    Ideal.prime_of_isPrime (fun he => by
      have ht := size_delta
      rw [he,Ideal.absNorm_bot] at ht
      contradiction) max_delta.isPrime
  have he := rad_norm.symm
  rw [h,map_mul] at he
  rcases hn.irreducible.isUnit_or_isUnit he with hd|hk
  · exact .inl (top_of_norm hd)
  · exact .inr (by rw [h,top_of_norm hk,Ideal.mul_top])

theorem cancel {I : Ideal (𝓞 B)} {x a : 𝓞 B}
    (hx : x ≠ 0) (h : I * Ideal.span {x} = Ideal.span {a}) :
    Submodule.IsPrincipal I := by
  have ha : Ideal.span {a} ≤ Ideal.span {x} := h ▸ Ideal.mul_le_right
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (ha (Ideal.mem_span_singleton_self a))
  refine ⟨⟨b,?_⟩⟩
  apply Ideal.span_singleton_mul_left_injective hx
  change I * Ideal.span {x} = Ideal.span {b} * Ideal.span {x}
  rw [h,Ideal.span_singleton_mul_span_singleton,mul_comm b,← hb]

theorem trace_mem (J : Ideal (𝓞 B)) (hj : ∀ x ∈ J, c x ∈ J)
    {x : 𝓞 B} (hx : x ∈ J) :
    x + c x ∈ Ideal.span {i (generator (J.comap i))} := by
  obtain ⟨a,ha⟩ := fixed (x:=x+c x) (by rw [map_add,invol,add_comm])
  have hm : a ∈ J.comap i := by
    change i a ∈ J
    rw [ha]
    exact J.add_mem hx (hj _ hx)
  rw [← ha,Ideal.mem_span_singleton]
  exact map_dvd i ((mem_iff_generator_dvd _).mp hm)

/-- Contract an invariant ideal to (a). Its extension lies between J and rJ.
The quotient ideal therefore divides (r), which has prime relative norm. -/
theorem invariant (J : Ideal (𝓞 B)) (h0 : J ≠ 0) (hj : ∀ x ∈ J, c x ∈ J) :
    Submodule.IsPrincipal J := by
  let a := i (generator (J.comap i))
  let P := Ideal.span {a}
  have hp : P ≤ J := (Ideal.span_singleton_le_iff_mem _).mpr (generator_mem (J.comap i))
  have hle : Ideal.span {r} * J ≤ P := by
    apply Ideal.span_singleton_mul_le_iff.mpr
    intro x hx
    have he : r*x =
        (integralEta*x+c (integralEta*x)) - (1-integralEta)*(x+c x) := by
      rw [map_mul,c_eta,r]
      ring
    rw [he]
    exact P.sub_mem (trace_mem J hj (J.mul_mem_left _ hx))
      (P.mul_mem_left _ (trace_mem J hj hx))
  obtain ⟨D,hD⟩ := Ideal.dvd_iff_le.mpr hp
  obtain ⟨K,hK⟩ := Ideal.dvd_iff_le.mpr hle
  have h : Ideal.span {r} = D*K := by
    apply mul_left_cancel₀ h0
    rw [← mul_assoc,← hD,← hK,mul_comm]
  rcases rad_factor h with hd|hd
  · rw [hd,Ideal.mul_top] at hD
    exact ⟨⟨a,hD.symm⟩⟩
  · rw [hd] at hD
    exact cancel rad_ne hD.symm

end Descent

end

end UnitDistance.BinaryTower.Direct
