module

public import UnitDistance.BinaryTower.DirectPositive
public import UnitDistance.RelativeUnitsHilbert90

@[expose] public section

/-! On the ring of integers, conjugate ideals multiply to the extension of their relative norm. -/
namespace UnitDistance.BinaryTower.Direct
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open NumberField Polynomial
noncomputable section

namespace Descent

abbrev i := algebraMap (𝓞 A) (𝓞 B)
def c : 𝓞 B ≃ₐ[𝓞 A] 𝓞 B := RingOfIntegers.mapAlgEquiv j
def r := 2*integralEta-1

theorem invol (x : 𝓞 B) : c (c x) = x := by
  apply RingOfIntegers.ext
  exact j_apply x

theorem fixed {x : 𝓞 B} (h : c x = x) : ∃ a, i a = x := by
  apply RelativeUnits.invariant_integer_descends (F:=A) (K:=B) j j_ne x
  exact congrArg (algebraMap (𝓞 B) B) h

theorem c_eta : c integralEta = 1-integralEta := by
  apply IsFractionRing.injective (𝓞 B) B
  rw [map_sub,map_one]
  exact j_eta

theorem c_r : c r = -r := by
  rw [r,map_sub,map_mul,map_ofNat,c_eta,map_one]
  ring

theorem norm_eq (x : 𝓞 B) :
    Algebra.intNorm (𝓞 A) (𝓞 B) x = RingOfIntegers.norm A x := by
  apply IsFractionRing.injective (𝓞 A) A
  rw [Algebra.algebraMap_intNorm (K:=A) (L:=B)]
  rfl

theorem norm_mul (x : 𝓞 B) : i (RingOfIntegers.norm A x) = x * c x := by
  apply IsFractionRing.injective (𝓞 B) B
  rw [map_mul]
  exact norm_product x

theorem norm_r : RingOfIntegers.norm A r = -(delta.ev root) := by
  apply FaithfulSMul.algebraMap_injective (𝓞 A) (𝓞 B)
  rw [map_neg,← integral_sqrt]
  change i (RingOfIntegers.norm A r) = -(r^2)
  rw [norm_mul,c_r,mul_neg,sq]

abbrev nrm := Ideal.relNorm (𝓞 A) (S:=𝓞 B)

theorem nrm_span (x : 𝓞 B) : nrm (Ideal.span {x}) = Ideal.span {RingOfIntegers.norm A x} := by
  rw [nrm,Ideal.relNorm_singleton,norm_eq]

theorem nrm_abs (I : Ideal (𝓞 B)) : (nrm I).absNorm = I.absNorm :=
  Ideal.absNorm_relNorm (𝓞 A) (𝓞 B) I

theorem equal_norm {I J : Ideal (𝓞 B)} (h0 : I ≠ ⊥)
    (h : J ≤ I) (e : J.absNorm = I.absNorm) : I = J := by
  obtain ⟨K,hK⟩ := Ideal.dvd_iff_le.mpr h
  have hl : 0 < I.absNorm := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr h0)
  rw [hK,map_mul] at e
  have hu : K.absNorm = 1 := Nat.eq_of_mul_eq_mul_left hl (by rw [e,mul_one])
  rw [hK,Ideal.absNorm_eq_one_iff.mp hu,Ideal.mul_top]

theorem norm_pair (I : Ideal (𝓞 B)) (h0 : I ≠ ⊥) :
    I * I.map c = (nrm I).map i := by
  have hc : nrm (I.map c) = nrm I := Ideal.relNorm_map_algEquiv c I
  have hI : (I.map c).absNorm = I.absNorm := by
    rw [← nrm_abs,hc,nrm_abs]
  apply equal_norm
  · change I * I.map c ≠ 0
    apply mul_ne_zero h0
    exact Ideal.absNorm_eq_zero_iff.not.mp (hI ▸ Ideal.absNorm_eq_zero_iff.not.mpr h0)
  · rw [nrm,Ideal.map_relNorm]
    apply Ideal.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    change i (Algebra.intNorm (𝓞 A) (𝓞 B) x) ∈ I * I.map c
    rw [norm_eq,norm_mul]
    exact Ideal.mul_mem_mul hx (Ideal.mem_map_of_mem c hx)
  · rw [i,Ideal.absNorm_algebraMap,← IsFractionRing.finrank_eq (𝓞 A) A (𝓞 B) B,
      degree_relB,map_mul,nrm_abs,hI,sq]

end Descent

end

end UnitDistance.BinaryTower.Direct
