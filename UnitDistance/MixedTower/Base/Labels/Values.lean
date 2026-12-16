module

public import UnitDistance.MixedTower.Base.Labels.Places

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-!
# Normalized prime valuations and explicit uniformizers
-/

noncomputable section
open NumberField IsDedekindDomain UnitDistance.NumberFieldAnalysis UnitDistance.Sqrt241.Genus
open WithZero
namespace UnitDistance.MixedTower.Base

namespace Labels

theorem pow_inj {a b : ℤᵐ⁰} {n : ℕ} (hn : n ≠ 0) (h : a^n = b^n) : a=b := by
  rcases lt_trichotomy a b with hl|he|hg
  · exact False.elim ((pow_lt_pow_left₀ hl zero_le hn).ne h)
  · exact he
  · exact False.elim ((pow_lt_pow_left₀ hg zero_le hn).ne h.symm)

end Labels

namespace Data
open Labels

variable {B : Type} [Field B] [NumberField B] (D : Data B)
include D in
theorem prime_val {p e f : ℕ} (hp : p.Prime) (ht : Octic.LocalType B p e f)
    (v : Place B) (hv : (p:𝓞 B) ∈ v.asIdeal) :
    v.valuation B (p:B) = exp (-1 : ℤ) ^ e := by
  have := D.galois
  have : Fact p.Prime := ⟨hp⟩
  have hover := lies_over hp _ hv
  have hne : (p:𝓞 B) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hm : Ideal.map (algebraMap ℤ (𝓞 B)) (rationalPrimeIdeal p) =
      Ideal.span {(p:𝓞 B)} := by simp [rationalPrimeIdeal,Ideal.map_span]
  have hmap : Ideal.map (algebraMap ℤ (𝓞 B)) (rationalPrimeIdeal p) ≠ ⊥ := by
    rw [hm,Ne,Ideal.span_singleton_eq_bot]
    exact hne
  rw [← map_natCast (algebraMap (𝓞 B) B),v.valuation_of_algebraMap,
    v.intValuation_eq_exp_neg_multiplicity hne,← hm,
    ← Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ _ hmap,
    ← Ideal.ramificationIdxIn_eq_ramificationIdx (rationalPrimeIdeal p) v.asIdeal Gal(B/ℚ),ht.1,← exp_nsmul]
  simp

theorem i_val (v : Place B) : v.valuation B D.i = 1 := by
  apply Labels.pow_inj (by decide : 2 ≠ 0)
  rw [← map_pow,D.i_sq,Valuation.map_neg,map_one,one_pow]

theorem gaussian_val (v : Place B) :
    v.valuation B (1+D.i) ^ 2 = v.valuation B 2 := by
  rw [← map_pow,show (1+D.i)^2 = 2*D.i by linear_combination D.i_sq,map_mul,D.i_val,mul_one]

theorem dy_two (k : Fin 4) : (D.dyPlace k).valuation B 2 = exp (-1 : ℤ) ^ 2 := by
  have h := D.prime_val (by decide) D.type_two (D.dyPlace k)
  norm_num at h
  simpa using h (D.dyPlace_spec k).1

theorem dy_three (k : Fin 4) : (D.dyPlace k).valuation B 3 = 1 := by
  have hne : (3:𝓞 B) ∉ (D.dyPlace k).asIdeal := by
    intro h
    have hn := D.norm_at (by decide) D.type_three (D.dyPlace k)
    norm_num [D.dyPlace_norm] at hn
    exact hn h
  have h := ((D.dyPlace k).intValuation_eq_one_iff_mem_primeCompl (3:𝓞 B)).mpr hne
  rw [← map_ofNat (algebraMap (𝓞 B) B) 3,HeightOneSpectrum.valuation_of_algebraMap]
  exact h

theorem dyPi_val (k : Fin 4) : (D.dyPlace k).valuation B (D.dyPi k) = exp (-1 : ℤ) := by
  have he : (D.dyPlace k).valuation B (1+D.i) = exp (-1 : ℤ) :=
    Labels.pow_inj (by decide : 2 ≠ 0) ((D.gaussian_val _).trans (D.dy_two k))
  have hf : (D.dyPlace k).valuation B (1-D.i) = exp (-1 : ℤ) := by
    rw [show 1-D.i = -D.i*(1+D.i) by linear_combination D.i_sq,map_mul,Valuation.map_neg,D.i_val,
      one_mul,he]
  fin_cases k
  · change (D.dyPlace 0).valuation B (-1-D.i) = _
    rw [show -1-D.i = -(1+D.i) by ring,Valuation.map_neg]
    exact he
  · change (D.dyPlace 1).valuation B (3+3*D.i) = _
    rw [show 3+3*D.i = 3*(1+D.i) by ring,map_mul,D.dy_three,one_mul]
    exact he
  · change (D.dyPlace 2).valuation B (-1+D.i) = _
    rw [show -1+D.i = -(1-D.i) by ring,Valuation.map_neg]
    exact hf
  · change (D.dyPlace 3).valuation B (3-3*D.i) = _
    rw [show 3-3*D.i = 3*(1-D.i) by ring,map_mul,D.dy_three,one_mul]
    exact hf

theorem tm_two (k : Fin 3) : (D.tmPlace k).valuation B 2 = 1 := by
  have hn := D.norm_at (by decide) D.type_two (D.tmPlace k)
  have hne : (2:𝓞 B) ∉ (D.tmPlace k).asIdeal := by
    norm_num [D.tmPlace_norm] at hn
    rw [hn]
    split <;> decide
  have h := ((D.tmPlace k).intValuation_eq_one_iff_mem_primeCompl (2:𝓞 B)).mpr hne
  rw [← map_ofNat (algebraMap (𝓞 B) B) 2,HeightOneSpectrum.valuation_of_algebraMap]
  exact h

theorem tm_three (k : Fin 3) :
    (D.tmPlace k).valuation B 3 = if k=0 then exp (-1 : ℤ) ^ 4 else 1 := by
  split
  · subst k
    have h := D.prime_val (by decide) D.type_three (D.tmPlace 0)
    norm_num at h
    simpa using h D.tmPlace_three
  · rename_i hk
    have hn := D.norm_at (by decide) D.type_three (D.tmPlace k)
    norm_num [D.tmPlace_norm,hk] at hn
    have h := ((D.tmPlace k).intValuation_eq_one_iff_mem_primeCompl (3:𝓞 B)).mpr hn
    rw [← map_ofNat (algebraMap (𝓞 B) B) 3,HeightOneSpectrum.valuation_of_algebraMap]
    exact h

theorem tm_five (k : Fin 3) :
    (D.tmPlace k).valuation B 5 = if k=0 then 1 else exp (-1 : ℤ) ^ 4 := by
  split
  · subst k
    have hn := D.norm_at (by decide) D.type_five (D.tmPlace 0)
    norm_num [D.tmPlace_norm] at hn
    have h := ((D.tmPlace 0).intValuation_eq_one_iff_mem_primeCompl (5:𝓞 B)).mpr hn
    rw [← map_ofNat (algebraMap (𝓞 B) B) 5,HeightOneSpectrum.valuation_of_algebraMap]
    exact h
  · rename_i hk
    have h := D.prime_val (by decide) D.type_five (D.tmPlace k)
    norm_num at h
    simpa using h (D.tmPlace_five k hk).1

theorem tm_z (k : Fin 3) : (D.tmPlace k).valuation B D.z = exp (-1 : ℤ) := by
  apply Labels.pow_inj (by decide : 4 ≠ 0)
  rw [← map_pow,D.z_four,Valuation.map_neg,show (15:B) = 3*5 by norm_num,map_mul,
    D.tm_three,D.tm_five]
  split <;> simp

theorem tm_gaussian (k : Fin 3) : (D.tmPlace k).valuation B (1+D.i) = 1 := by
  apply Labels.pow_inj (by decide : 2 ≠ 0)
  rw [D.gaussian_val,D.tm_two,one_pow]

theorem tmPi_val (k : Fin 3) : (D.tmPlace k).valuation B (D.tmPi k) = exp (-1 : ℤ) := by
  fin_cases k <;> simp [tmPi,map_mul,D.tm_gaussian,D.i_val,D.tm_z]

theorem tmUnit_val (k : Fin 3) : (D.tmPlace k).valuation B (D.tmUnit k) = 1 := by
  unfold tmUnit
  split
  · exact D.tm_gaussian k
  · exact D.tm_two k

end Data
end UnitDistance.MixedTower.Base
