module

public import UnitDistance.BinaryTower.DirectTraceData

@[expose] public section

/-! A square relation with trace one forces the dyadic residue extension to have degree two. -/
namespace UnitDistance.BinaryTower.Direct
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open NumberField Polynomial
noncomputable section

open Descent

section
variable {F : Type*} [CommRing F] {a y : F}

theorem ash_step (h : (2:F) = 0) (he : y^2-y+a = 0) {n : ℕ} {b : F}
    (hw : y^n = y+b) : y^(n*2) = y+(a+b^2) := by
  rw [pow_mul,hw]
  linear_combination he+(y*b-a)*h

theorem ash4 (h : (2:F) = 0) (he : y^2-y+a = 0)
    (ht : a^1+a^2+a^4+a^8 = 1) : y^16 = y+1 := by
  have h₂ : y^2 = y+a := by linear_combination he-a*h
  have h₄ := ash_step h he h₂
  have h₈ := ash_step h he h₄
  have h₁₆ := ash_step h he h₈
  change y^16 = _ at h₁₆
  rw [h₁₆,← ht]
  have hs (u v : F) : (u+v)^2=u^2+v^2 := by linear_combination u*v*h
  simp only [hs]
  ring

theorem ash5 (h : (2:F) = 0) (he : y^2-y+a = 0)
    (ht : a^1+a^2+a^4+a^8+a^16 = 1) : y^32 = y+1 := by
  have h₂ : y^2 = y+a := by linear_combination he-a*h
  have h₄ := ash_step h he h₂
  have h₈ := ash_step h he h₄
  have h₁₆ := ash_step h he h₈
  have h₃₂ := ash_step h he h₁₆
  change y^32 = _ at h₃₂
  rw [h₃₂,← ht]
  have hs (u v : F) : (u+v)^2=u^2+v^2 := by linear_combination u*v*h
  simp only [hs]
  ring

end

theorem norm_above (P : Ideal (𝓞 A)) :
    (P.map i).absNorm = P.absNorm^2 := by
  rw [i,Ideal.absNorm_algebraMap,← IsFractionRing.finrank_eq (𝓞 A) A (𝓞 B) B,degree_relB]

theorem full_residue (P : Ideal (𝓞 A)) [hP : P.IsMaximal] (hp : P ≠ ⊥)
    (h : ∀ Q : Ideal (𝓞 B), Q.IsMaximal → P.map i ≤ Q → Q.absNorm = P.absNorm → False) :
    (P.map i).IsMaximal := by
  have hc := Ideal.prime_of_isPrime hp hP.isPrime
  have hn : 1 < P.absNorm := by
    have hz := Ideal.absNorm_eq_zero_iff.not.mpr hp
    have he := Ideal.absNorm_eq_one_iff.not.mpr hP.ne_top
    omega
  have ht : P.map i ≠ ⊤ := by
    apply Ideal.absNorm_eq_one_iff.not.mp
    rw [norm_above]
    exact (one_lt_pow₀ hn (by decide : 2 ≠ 0)).ne'
  obtain ⟨Q,hQ,hPQ⟩ := Ideal.exists_le_maximal _ ht
  have hle : nrm (P.map i) ≤ nrm Q := Ideal.relNorm_mono _ hPQ
  rw [nrm,i,Ideal.relNorm_algebraMap,← IsFractionRing.finrank_eq (𝓞 A) A (𝓞 B) B,
    degree_relB,← Ideal.dvd_iff_le,dvd_prime_pow hc] at hle
  obtain ⟨k,hk,he⟩ := hle
  rw [associated_iff_eq] at he
  have hm := congrArg Ideal.absNorm he
  rw [Ideal.absNorm_relNorm,map_pow] at hm
  interval_cases k
  · rw [pow_zero] at hm
    exact (hQ.ne_top (Ideal.absNorm_eq_one_iff.mp hm)).elim
  · rw [pow_one] at hm
    exact (h Q hQ hPQ hm).elim
  · have hq : Q ≠ ⊥ := by
      apply Ideal.absNorm_eq_zero_iff.not.mp
      rw [hm]
      exact pow_ne_zero _ (by omega)
    have heq := equal_norm hq hPQ ((norm_above P).trans hm.symm)
    rwa [← heq]

def after (P : Ideal (𝓞 B)) := (Ideal.Quotient.mk P).comp i

theorem inert {v : V} [hP : (primeOf v).IsMaximal] (hp : 0 < (primeOf v).absNorm)
    (hd : (2:𝓞 A) ∈ primeOf v)
    (h : ∀ {F : Type} [Field F] {x y : F}, H x = 0 → ((2:ℕ):F) = 0 → v.ev x = 0 →
      y^2-y+m.ev x = 0 → y^(primeOf v).absNorm = y+1) :
    ((primeOf v).map i).IsMaximal := by
  apply full_residue _ (Ideal.absNorm_eq_zero_iff.not.mp hp.ne')
  intro Q hQ hle hq
  let F := 𝓞 B ⧸ Q
  let _ : Field F := Ideal.Quotient.field Q
  let _ : Finite F := (Ideal.absNorm_ne_zero_iff Q).mp (hq.symm ▸ hp.ne')
  let _ : Fintype F := Fintype.ofFinite F
  let f := Ideal.Quotient.mk Q
  let x := after Q root
  let y := f integralEta
  have hx : H x = 0 := by unfold x; rw [← map_H,eq_root,map_zero]
  have hm (a : 𝓞 A) (ha : a ∈ primeOf v) : after Q a = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.mem_map_of_mem i ha))
  have h₂ := hm 2 hd
  rw [map_ofNat] at h₂
  have hv := hm (v.ev root) (Ideal.mem_span_singleton_self _)
  rw [V.map_ev] at hv
  have he : y^2-y+m.ev x = 0 := by
    have h' := congrArg f eta_onO
    rw [map_add,map_sub,map_pow,map_zero] at h'
    change y^2-y+after Q (m.ev root) = 0 at h'
    rw [V.map_ev] at h'
    exact h'
  have hf : Fintype.card F = (primeOf v).absNorm := by
    rw [← hq,Fintype.card_eq_nat_card,Ideal.absNorm_apply,Submodule.cardQuot_apply]
  have hy := FiniteField.pow_card y
  rw [hf,h hx (by simpa using h₂) hv he] at hy
  exact one_ne_zero (add_left_cancel (hy.trans (add_zero y).symm))

def D4 := (primeOf dyad4).map i
def D5 := (primeOf dyad5).map i

instance prime4 : D4.IsMaximal := by
  apply inert (by rw [size_dyad4]; decide)
  · rw [← dyadic_product]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  intro F _ x y hx h₂ hv he
  rw [size_dyad4]
  exact ash4 (by simpa using h₂) he (trace4 hx h₂ hv)

instance prime5 : D5.IsMaximal := by
  apply inert (by rw [size_dyad5]; decide)
  · rw [← dyadic_product]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)
  intro F _ x y hx h₂ hv he
  rw [size_dyad5]
  exact ash5 (by simpa using h₂) he (trace5 hx h₂ hv)

theorem norm_D4 : D4.absNorm = 256 := by rw [D4,norm_above,size_dyad4]; rfl
theorem norm_D5 : D5.absNorm = 1024 := by rw [D5,norm_above,size_dyad5]; rfl

theorem two_B : Ideal.span {(2:𝓞 B)} = D4*D5 := by
  have ht := congrArg (Ideal.map i) dyadic_split
  rw [Ideal.map_span,Set.image_singleton,map_ofNat,Ideal.map_mul] at ht
  exact ht

end

end UnitDistance.BinaryTower.Direct
