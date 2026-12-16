module

public import UnitDistance.BinaryTower.DirectRadicands
public import UnitDistance.BinaryTower.DirectDigitTrace

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

/-! Use the exact units of the presentation. An odd power gives a global
integer lifting each tangent coordinate at both dyads. -/

noncomputable section
open WithZero NumberField IsDedekindDomain
open scoped NumberField
open UnitDistance.MixedTower.Relations

namespace UnitDistance.BinaryTower.DirectRelations

open Direct
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

def X : 𝓞 B := algebraMap (𝓞 A) (𝓞 B) root
def Y : 𝓞 B := integralEta

theorem X_root : H X = 0 := by rw [X,← map_H,eq_root,map_zero]

theorem XY_root : Y^2-Y+m.ev X = 0 := by
  rw [X,← V.map_ev]
  exact eta_onO

variable {R : Type*} [CommRing R]

theorem X_map (f : 𝓞 B →+* R) : H (f X) = 0 := by rw [← map_H,X_root,map_zero]

theorem XY_map (f : 𝓞 B →+* R) : f Y ^ 2-f Y+m.ev (f X) = 0 := by
  rw [← V.map_ev,← map_pow,← map_sub,← map_add,XY_root,map_zero]

theorem table_uni (j : Fin 9) : (tableUnit j).ev X Y = uni j := by
  revert j
  refine Fin.addCases (m:=5) (n:=4) ?_ ?_
  · intro j
    rw [uni,units,tableUnit,Fin.append_left,Fin.append_left,W.ev_C,X,← V.map_ev]
    rfl
  intro j
  rw [uni,units,tableUnit,Fin.append_right,Fin.append_right,W.ev_adj,X,← V.map_ev]
  rfl

theorem ev_map (a : W) (f : 𝓞 B →+* R) :
    a.ev (f X) (f Y) = f (a.ev X Y) := by
  simp only [W.ev,map_add,map_mul,V.map_ev]

theorem table_uni_map (f : 𝓞 B →+* R) (j : Fin 9) :
    (tableUnit j).ev (f X) (f Y) = f (uni j) := by rw [ev_map,table_uni]

theorem exact_digit (j : Fin 9) :
    ∃ a : 𝓞 B, uni j ^ 86955 = 1+2*a ∧ 2 ∣ a-(tableDigit j).ev X Y := by
  let ρ := Ideal.Quotient.mk (Ideal.span {(4:𝓞 B)})
  have h₄ : (4 : 𝓞 B ⧸ Ideal.span {(4:𝓞 B)}) = 0 := by
    rw [← map_ofNat ρ]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have h := table_pow (X_map ρ) (XY_map ρ) (by simpa using h₄) j
  rw [table_uni_map,ev_map] at h
  let a := (tableDigit j).ev X Y
  have he : ρ (uni j ^ 86955 - (1+2*a)) = 0 := by
    rw [map_sub,map_pow,map_add,map_one,map_mul,map_ofNat,sub_eq_zero]
    exact h
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp he)
  refine ⟨a+2*b,?_,b,?_⟩
  · linear_combination hb
  change a+2*b-a = 2*b
  ring

def digit (j : Fin 9) : 𝓞 B := (exact_digit j).choose

theorem digit_pow (j : Fin 9) : uni j ^ 86955 = 1+2*digit j := (exact_digit j).choose_spec.1

theorem digit_residue (f : 𝓞 B →+* R) (h : (2:R)=0) (j : Fin 9) :
    f (digit j) = (tableDigit j).ev (f X) (f Y) := by
  obtain ⟨b,hb⟩ := (exact_digit j).choose_spec.2
  rw [ev_map,← sub_eq_zero,← map_sub,show digit j-(tableDigit j).ev X Y = 2*b from hb,
    map_mul,map_ofNat,h,zero_mul]

theorem param_product : param 0 * param 1 = 2 := by
  change algebraMap (𝓞 A) (𝓞 B) (dyad4.ev root) *
    algebraMap (𝓞 A) (𝓞 B) (dyad5.ev root) = 2
  rw [← map_mul,dyadic_product,map_ofNat]

theorem value_two (j : Fin 2) : (dyads j).valuation B 2 = exp (-1 : ℤ) := by
  have he : (param 0 : B) * (param 1 : B) = 2 := by
    change algebraMap (𝓞 B) B (param 0) * algebraMap (𝓞 B) B (param 1) = 2
    rw [← map_mul,param_product,map_ofNat]
  rw [← he,map_mul]
  rcases (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide +kernel) j with rfl|rfl
  · rw [param_value 0,param_other (show (1:Fin 2) ≠ 0 by decide),mul_one]
  · rw [param_value 1,param_other (show (0:Fin 2) ≠ 1 by decide),one_mul]

theorem vanishing_param {P : HeightOneSpectrum (𝓞 B)} (f : 𝓞 B →+* R)
    (h : RingHom.ker f = P.asIdeal) {j : Fin 2} (hj : dyads j = P) :
    f (param j) = 0 := by
  rw [← RingHom.mem_ker,h,← hj,← param_ideal]
  exact Ideal.mem_span_singleton_self _

theorem param_ev (f : 𝓞 B →+* R) (j : Fin 2) :
    (![dyad4,dyad5] j).ev (f X) = f (param j) := by
  rw [← V.map_ev,X,← V.map_ev]
  rfl

theorem no_residue (j : Fin 2) {F : Type} [Field F] [Fintype F]
    (f : 𝓞 B →+* F) (h : RingHom.ker f = (dyads j).asIdeal)
    (hc : Fintype.card F = (dyads j).asIdeal.absNorm) :
    ∀ t : F, t^2+t-f (digit 5) ≠ 0 := by
  have hp : f (param j) = 0 := vanishing_param f h rfl
  have hm : (2:𝓞 B) ∈ (dyads j).asIdeal := by
    rw [← param_ideal,Ideal.mem_span_singleton,← param_product]
    fin_cases j
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
  have h₂ : (2:F) = 0 := by rw [← map_ofNat f,← RingHom.mem_ker,h]; exact hm
  have hv : ((2:ℕ):F) = 0 := by simpa using h₂
  rw [← param_ev] at hp
  rw [digit_residue f h₂]
  intro t
  have ht := FiniteField.pow_card t
  rw [hc] at ht
  fin_cases j
  · change t^D4.absNorm = t at ht
    rw [norm_D4] at ht
    exact no_digit8 (X_map f) (XY_map f) hv hp t ht
  · change t^D5.absNorm = t at ht
    rw [norm_D5] at ht
    exact no_digit10 (X_map f) (XY_map f) hv hp t ht

end UnitDistance.BinaryTower.DirectRelations
