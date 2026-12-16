module

public import UnitDistance.MixedTower.Base.Norm
public import UnitDistance.MixedTower.Base.Places
public import UnitDistance.MixedTower.Base.Independence
public import Mathlib.RingTheory.DedekindDomain.AdicValuation

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

/-!
# The eleven radicals are S-units

In the integral quadratic coordinates the extra square factor 144
can be removed. Their norms are certified by integer computation.
-/

noncomputable section
open NumberField IsDedekindDomain UnitDistance.MixedTower.Sieve
namespace UnitDistance.MixedTower.Base

def iC := coords 0 1 0 0 0 0 0 0
def rC := coords 0 1 0 (-2) 0 0 0 0
def zC := coords (-1) 0 (-1) (-1) 2 0 0 0
def uC := coords (-7) 2 2 2 (-2) (-4) (-2) 2
def vC := coords 1 (-10) 4 2 (-2) 4 (-2) (-2)

def unitC : Fin 11 → Oct := ![
  coords 0 (-1) 1 1 (-1) 1 0 0,
  coords 0 (-1) (-1) (-1) 1 1 0 0,
  coords 1 0 0 2 (-1) (-1) 0 0,
  coords 0 1 0 0 0 0 0 0,
  coords (-3) 2 0 (-2) 1 (-1) 0 1,
  coords (-1) (-1) 0 (-1) 1 0 0 0,
  coords (-1) 0 (-1) 1 0 (-1) 0 0,
  coords 1 0 0 1 (-1) (-1) 0 0,
  coords (-2) (-3) 1 1 0 0 (-1) 0,
  coords 0 (-3) 1 1 (-1) 1 0 (-1),
  coords 6 (-1) 1 3 (-3) 1 0 (-1)]

def normTable : Fin 11 → ℤ := ![1,1,1,1,16,16,16,16,36,40,40]

theorem unitC_spec (j : Fin 11) : rad j iC rC uC vC = 144 * unitC j := by
  fin_cases j <;> decide +kernel

theorem unitC_norm (j : Fin 11) : octNorm (unitC j) = normTable j := by
  fin_cases j <;> decide +kernel

namespace Data
variable {B : Type} [Field B] [NumberField B] (D : Data B)

theorem eval_iC : D.eval8 iC = D.iO := by
  simp [iC,coords,eval8,eval4,eval2,qeval_apply]

theorem eval_zC : D.eval8 zC = D.zO := by
  apply RingOfIntegers.ext
  simp [zC,coords,eval8,eval4,eval2,qeval_apply,map_ofNat,w]
  ring

theorem eval_rC : D.eval8 rC = D.rO := by
  rw [show rC = iC * zC^2 by decide +kernel,map_mul,D.eval_iC,map_pow,D.eval_zC]
  apply RingOfIntegers.ext
  simp only [map_mul,map_pow,coe_iO,coe_rO,coe_zO]
  exact D.r_eq.symm

theorem eval_uC : D.eval8 uC = D.uO := by
  have he : 2*uC = -(1+iC)*(rC+3)*zC := by decide +kernel
  apply mul_left_cancel₀ (show (2 : 𝓞 B) ≠ 0 by norm_num)
  rw [← map_ofNat D.eval8 2,← map_mul,he]
  simp only [map_mul,map_neg,map_add,map_one,map_ofNat,D.eval_iC,D.eval_rC,D.eval_zC]
  apply RingOfIntegers.ext
  simp only [map_mul,map_neg,map_add,map_one,map_ofNat,coe_iO,coe_rO,coe_zO,coe_uO]
  linear_combination -2 * D.u_eq

theorem eval_vC : D.eval8 vC = D.vO := by
  have he : uC*vC = 3*iC*rC := by decide +kernel
  apply mul_left_cancel₀ (show D.uO ≠ 0 by
    intro h
    exact D.u_ne (congrArg (algebraMap (𝓞 B) B) h))
  rw [D.uvO,← D.eval_uC,← map_mul,he,map_mul,map_mul,map_ofNat,D.eval_iC,D.eval_rC]

theorem radical_eq (j : Fin 11) : D.radical j = 144 * D.eval8 (unitC j) := by
  have h := congrArg D.eval8 (unitC_spec j)
  simpa only [radical,map_rad,D.eval_iC,D.eval_rC,D.eval_uC,D.eval_vC,map_mul,map_ofNat] using h

theorem unit_norm (j : Fin 11) : Algebra.norm ℤ (D.eval8 (unitC j)) = normTable j := by
  rw [D.norm_eval8,unitC_norm]

theorem radical_norm (j : Fin 11) :
    Ideal.absNorm (Ideal.span {D.radical j}) = 144^8 * (normTable j).natAbs := by
  rw [D.radical_eq,← Ideal.span_singleton_mul_span_singleton,map_mul,
    Ideal.absNorm_span_singleton (D.eval8 _),D.unit_norm]
  have h := Ideal.absNorm_span_natCast (S := 𝓞 B) 144
  rw [RingOfIntegers.rank,D.degree] at h
  norm_num at h ⊢
  simp [h]

theorem radical_dvd (j : Fin 11) : D.radical j ∣ (30 : 𝓞 B)^36 := by
  have hd : Ideal.absNorm (Ideal.span {D.radical j}) ∣ 30^36 := by
    rw [D.radical_norm]
    fin_cases j <;> decide +kernel
  apply dvd_trans (Ideal.mem_span_singleton.mp (Ideal.absNorm_mem (Ideal.span {D.radical j})))
  obtain ⟨m,hm⟩ := hd
  refine ⟨m,?_⟩
  have hm' := congrArg (Nat.castRingHom (𝓞 B)) hm
  norm_num at hm' ⊢
  exact hm'

theorem radical_valuation (j : Fin 11) (v : HeightOneSpectrum (𝓞 B)) (hv : v ∉ S B) :
    v.valuation B (rad j D.i D.r D.u D.v) = 1 := by
  rw [← D.coe_radical,HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff]
  intro h
  obtain ⟨y,hy⟩ := D.radical_dvd j
  exact hv (v.isPrime.mem_of_pow_mem 36 (hy.symm ▸ v.asIdeal.mul_mem_right y h))

end Data
end UnitDistance.MixedTower.Base
