module

public import UnitDistance.MixedTower.Base.Field
public import UnitDistance.MixedTower.Sieve.Frame
public import Mathlib.Tactic.ComputeDegree

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-!
# Pure quartic coordinates and quadratic steps

The apparently nested radicals collapse to z⁴ = −15. Over ℚ(i)
one can take the integral quadratic generators ω and w. Their defining
equations have discriminants −15 and 1 − 2ω respectively.
-/

noncomputable section
open NumberField Polynomial
namespace UnitDistance.MixedTower.Base.Data
variable {B : Type} [Field B] [NumberField B] (D : Data B)

theorem frame : Sieve.Frame D.i D.r D.u D.v :=
  ⟨D.i_sq,D.r_sq,D.u_sq,D.v_sq,D.uv⟩

theorem frameO : Sieve.Frame D.iO D.rO D.uO D.vO :=
  ⟨D.iO_sq,D.rO_sq,D.uO_sq,D.vO_sq,D.uvO⟩

def z : B := ((D.i - 1) * D.u - (1 + D.i) * D.v) / 6

theorem z_sq : D.z ^ 2 = -D.i * D.r := by
  unfold z
  linear_combination ((D.i - 1)^2 / 36) * D.u_sq +
    ((1 + D.i)^2 / 36) * D.v_sq - ((D.i^2 - 1) / 18) * D.uv +
    ((5 / 2 : B) - D.i * D.r / 6) * D.i_sq

theorem z_four : D.z ^ 4 = -15 := by
  rw [show (4 : ℕ) = 2 * 2 by decide,pow_mul,D.z_sq,mul_pow,neg_sq,D.i_sq,D.r_sq]
  ring

theorem z_ne : D.z ≠ 0 := by
  intro h
  have := D.z_four
  norm_num [h] at this

theorem r_eq : D.r = D.i * D.z^2 := by
  rw [D.z_sq]
  linear_combination D.r * D.i_sq

theorem u_eq : D.u = -(1 + D.i) * (D.r + 3) * D.z / 2 := by
  apply mul_right_cancel₀ D.z_ne
  rw [div_mul_eq_mul_div,mul_assoc,← sq,D.z_sq]
  unfold z
  linear_combination (D.i - 1)/6 * D.u_sq - (1+D.i)/6 * D.uv -
    D.i*(1+D.i)/2 * D.r_sq - (4*D.r+15)/2 * D.i_sq

theorem ext_z {σ τ : Gal(B/ℚ)} (hi : σ D.i = τ D.i) (hz : σ D.z = τ D.z) :
    σ = τ := by
  apply D.ext_aut hi
  rw [D.u_eq,D.r_eq]
  simp only [map_neg,map_add,map_mul,map_div₀,map_pow,map_one,map_ofNat,hi,hz]

def zO : 𝓞 B := ⟨D.z,by
  apply IsIntegral.of_pow (n := 2) (by decide)
  rw [D.z_sq]
  exact D.i_int.neg.mul D.r_int⟩

@[simp] theorem coe_zO : (D.zO : B) = D.z := rfl

theorem zO_four : D.zO ^ 4 = -15 := by
  apply RingOfIntegers.ext
  simp only [map_pow,map_neg,map_ofNat,coe_zO,D.z_four]

theorem zO_sq : D.zO ^ 2 = -D.iO * D.rO := by
  apply RingOfIntegers.ext
  simp only [map_pow,map_neg,map_mul,coe_zO,coe_iO,coe_rO,D.z_sq]

omit [NumberField B] in
theorem integral_quadratic {x : B} (t m : 𝓞 B)
    (h : x^2 = (t : B) * x + (m : B)) : IsIntegral ℤ x := by
  apply isIntegral_trans (A := 𝓞 B)
  refine ⟨X^2 - (C t * X + C m), monic_X_pow_sub ?_, ?_⟩
  · compute_degree!
  · simp only [eval₂_sub,eval₂_pow,eval₂_add,eval₂_mul,eval₂_X,eval₂_C,h]
    exact sub_self _

def omega : B := (1 - D.z^2) / 2

theorem omega_sq : D.omega^2 = D.omega - 4 := by
  unfold omega
  linear_combination D.z_four / 4

def omegaO : 𝓞 B := ⟨D.omega, integral_quadratic 1 (-4) (by
  simp only [map_one,map_neg,map_ofNat,one_mul,D.omega_sq,sub_eq_add_neg])⟩

@[simp] theorem coe_omegaO : (D.omegaO : B) = D.omega := rfl

theorem omegaO_sq : D.omegaO^2 = D.omegaO - 4 := by
  apply RingOfIntegers.ext
  simp only [map_pow,map_sub,map_ofNat,coe_omegaO,D.omega_sq]

theorem z_sq_omega : D.z^2 = 1 - 2 * D.omega := by unfold omega; ring

def w : B := (1 + (1 + D.i)*D.omega + D.z) / 2

theorem w_sq : D.w^2 = (1 + (1+D.i)*D.omega) * D.w + (2*D.i - (1+D.i)*D.omega) := by
  unfold w
  linear_combination D.z_sq_omega / 4 - D.omega^2 / 4 * D.i_sq - D.i / 2 * D.omega_sq

def wO : 𝓞 B := ⟨D.w,integral_quadratic (1 + (1+D.iO)*D.omegaO)
    (2*D.iO - (1+D.iO)*D.omegaO) (by
  simp only [map_one,map_add,map_sub,map_mul,map_ofNat,coe_iO,coe_omegaO,D.w_sq])⟩

@[simp] theorem coe_wO : (D.wO : B) = D.w := rfl

theorem wO_sq : D.wO^2 =
    (1 + (1+D.iO)*D.omegaO) * D.wO + (2*D.iO - (1+D.iO)*D.omegaO) := by
  apply RingOfIntegers.ext
  simp only [map_pow,map_one,map_add,map_sub,map_mul,map_ofNat,coe_iO,coe_omegaO,coe_wO,D.w_sq]

end UnitDistance.MixedTower.Base.Data
