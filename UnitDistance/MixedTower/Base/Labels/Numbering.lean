module

public import UnitDistance.MixedTower.Base.Places

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-!
# Numbering the dyadic places by the reductions of ω and w
-/

noncomputable section
open NumberField IsDedekindDomain UnitDistance.NumberFieldAnalysis UnitDistance.Sqrt241.Genus
open scoped Pointwise
namespace UnitDistance.MixedTower.Base

abbrev Place (B : Type) [Field B] [NumberField B] := HeightOneSpectrum (𝓞 B)

namespace Labels

variable {B : Type} [Field B] [NumberField B]

def move (σ : Gal(B/ℚ)) (v : Place B) : Place B where
  asIdeal := σ⁻¹ • v.asIdeal
  isPrime := v.isPrime.smul σ⁻¹
  ne_bot := by
    intro h
    apply v.ne_bot
    have he := congrArg (fun I : Ideal (𝓞 B) => σ • I) h
    simpa using he

theorem move_mem (σ : Gal(B/ℚ)) (v : Place B) (x : 𝓞 B) :
    x ∈ (move σ v).asIdeal ↔ onO σ x ∈ v.asIdeal := Ideal.mem_inv_pointwise_smul_iff

theorem move_nat (σ : Gal(B/ℚ)) (v : Place B) (n : ℕ) :
    (n:𝓞 B) ∈ (move σ v).asIdeal ↔ (n:𝓞 B) ∈ v.asIdeal := by
  rw [move_mem,map_natCast]

theorem exists_place (B : Type) [Field B] [NumberField B] (p : ℕ) (hp : p.Prime) :
    ∃ v : Place B, (p:𝓞 B) ∈ v.asIdeal := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P,hP,hP'⟩ := exists_prime_liesOver B p
  have hn : rationalPrimeIdeal p ≠ ⊥ := by
    rw [rationalPrimeIdeal,Ne,Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero
  refine ⟨⟨P,hP,Ideal.ne_bot_of_liesOver_of_ne_bot hn P⟩,?_⟩
  simpa using (intCast_mem_iff (p:=p) P p).mpr (dvd_refl _)

theorem mem_complement (v : Place B) {x : 𝓞 B} (h : x*(1-x) ∈ v.asIdeal) :
    1-x ∈ v.asIdeal ↔ x ∉ v.asIdeal := by
  refine ⟨fun h' h'' => v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr ?_),
    (v.isPrime.mem_or_mem h).resolve_left⟩
  simpa using v.asIdeal.add_mem h' h''

end Labels

namespace Data
open Labels

variable {B : Type} [Field B] [NumberField B] (D : Data B)

theorem j_inv : D.j⁻¹ = D.j := inv_eq_of_mul_eq_one_right (by rw [← sq,D.j_sq])

theorem j_move (v : Place B) : (move D.j v).asIdeal = D.j • v.asIdeal := by
  change D.j⁻¹ • v.asIdeal = _
  rw [D.j_inv]

theorem j_move_twice (v : Place B) : move D.j (move D.j v) = v := by
  apply HeightOneSpectrum.ext
  rw [D.j_move,D.j_move,← mul_smul,← sq,D.j_sq,one_smul]

theorem j_iO : onO D.j D.iO = -D.iO := RingOfIntegers.ext D.j_i

theorem j_omegaO : onO D.j D.omegaO = 1 - D.omegaO := by
  apply RingOfIntegers.ext
  simp only [coe_onO,coe_omegaO,omega,D.z_sq,map_sub,map_neg,map_mul,
    map_div₀,map_one,map_ofNat,D.j_i,D.j_r]
  ring

theorem j_z : D.j D.z = D.i * D.z := by
  simp only [z,map_add,map_sub,map_mul,map_div₀,map_one,map_ofNat,D.j_i,D.j_u,D.j_v]
  linear_combination (D.v-D.u)/6 * D.i_sq

theorem j_wO : onO D.j D.wO = 1 - D.iO + D.iO * D.wO := by
  have he : D.j D.omega = 1 - D.omega := congrArg (fun x : 𝓞 B => (x:B)) D.j_omegaO
  apply RingOfIntegers.ext
  simp only [coe_onO,coe_wO,coe_iO,w,map_add,map_sub,map_mul,
    map_div₀,map_one,map_ofNat,D.j_i,D.j_z,he]
  linear_combination -(D.omega/2) * D.i_sq

def flipZ := D.aut (false,false,true)

theorem flipZ_spec :
    onO D.flipZ D.omegaO = D.omegaO ∧
    onO D.flipZ D.wO = 1 + (1+D.iO)*D.omegaO - D.wO := by
  have hi : D.flipZ D.i = D.i := (D.aut_spec _).1
  have hr : D.flipZ D.r = D.r := (D.aut_spec _).2.1
  have hu : D.flipZ D.u = -D.u := (D.aut_spec _).2.2
  have hv : D.flipZ D.v = -D.v := by
    apply mul_left_cancel₀ (show D.flipZ D.u ≠ 0 from (map_ne_zero _).mpr D.u_ne)
    rw [← map_mul,D.uv,map_mul,map_mul,map_ofNat,hi,hr,hu,neg_mul_neg,D.uv]
  have hz : D.flipZ D.z = -D.z := by
    simp only [z,map_div₀,map_sub,map_one,map_add,map_mul,map_ofNat,hi,hu,hv]
    ring
  have he : D.flipZ D.omega = D.omega := by
    simp only [omega,map_div₀,map_sub,map_pow,map_one,map_ofNat,hz,neg_sq]
  refine ⟨RingOfIntegers.ext he,?_⟩
  apply RingOfIntegers.ext
  simp only [coe_onO,coe_wO,coe_iO,coe_omegaO,w,map_add,map_sub,map_mul,
    map_div₀,map_one,map_ofNat,hi,hz,he]
  ring

theorem two_i (v : Place B) (h2 : (2:𝓞 B) ∈ v.asIdeal) : 1+D.iO ∈ v.asIdeal := by
  apply v.isPrime.mem_of_pow_mem 2
  rw [show (1+D.iO)^2 = 2*D.iO by linear_combination D.iO_sq]
  exact v.asIdeal.mul_mem_right _ h2

theorem two_omega (v : Place B) (h2 : (2:𝓞 B) ∈ v.asIdeal) :
    1-D.omegaO ∈ v.asIdeal ↔ D.omegaO ∉ v.asIdeal := by
  apply mem_complement
  rw [show D.omegaO * (1-D.omegaO) = 2*2 by linear_combination -D.omegaO_sq]
  exact v.asIdeal.mul_mem_right _ h2

theorem two_w (v : Place B) (h2 : (2:𝓞 B) ∈ v.asIdeal) :
    1-D.wO ∈ v.asIdeal ↔ D.wO ∉ v.asIdeal := by
  apply mem_complement
  rw [show D.wO*(1-D.wO) = (1+D.iO)*(D.omegaO*(1-D.wO)) - 2*D.iO by
    linear_combination -D.wO_sq]
  exact v.asIdeal.sub_mem (v.asIdeal.mul_mem_right _ (D.two_i v h2))
    (v.asIdeal.mul_mem_right _ h2)

theorem two_j (v : Place B) (h2 : (2:𝓞 B) ∈ v.asIdeal) :
    (D.omegaO ∈ (move D.j v).asIdeal ↔ D.omegaO ∉ v.asIdeal) ∧
    (D.wO ∈ (move D.j v).asIdeal ↔ D.wO ∈ v.asIdeal) := by
  rw [move_mem,D.j_omegaO,D.two_omega v h2,move_mem,D.j_wO]
  refine ⟨Iff.rfl,?_⟩
  have hh : (1-D.iO+D.iO*D.wO) - D.wO ∈ v.asIdeal := by
    rw [show 1-D.iO+D.iO*D.wO-D.wO = (2-(1+D.iO))*(1-D.wO) by ring]
    exact v.asIdeal.mul_mem_right _ (v.asIdeal.sub_mem h2 (D.two_i v h2))
  rw [← Ideal.Quotient.eq_zero_iff_mem,← Ideal.Quotient.eq_zero_iff_mem,
    Ideal.Quotient.eq.mpr hh]

theorem two_flip (v : Place B) (h2 : (2:𝓞 B) ∈ v.asIdeal) :
    (D.omegaO ∈ (move D.flipZ v).asIdeal ↔ D.omegaO ∈ v.asIdeal) ∧
    (D.wO ∈ (move D.flipZ v).asIdeal ↔ D.wO ∉ v.asIdeal) := by
  rw [move_mem,D.flipZ_spec.1,move_mem,D.flipZ_spec.2,
    show 1+(1+D.iO)*D.omegaO-D.wO = (1-D.wO)+(1+D.iO)*D.omegaO by ring,
    v.asIdeal.add_mem_iff_left (v.asIdeal.mul_mem_right D.omegaO (D.two_i v h2)),D.two_w v h2]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem dy_origin : ∃ v : Place B, (2:𝓞 B) ∈ v.asIdeal ∧ D.omegaO ∉ v.asIdeal ∧
    D.wO ∉ v.asIdeal := by
  have hω : ∃ v : Place B, (2:𝓞 B) ∈ v.asIdeal ∧ D.omegaO ∉ v.asIdeal := by
    obtain ⟨v,hv⟩ := exists_place B 2 (by decide)
    norm_num at hv
    by_cases h : D.omegaO ∈ v.asIdeal
    · refine ⟨move D.j v,?_,not_congr (D.two_j v hv).1 |>.mpr (not_not.mpr h)⟩
      rw [move_mem,map_ofNat]
      exact hv
    · exact ⟨v,hv,h⟩
  obtain ⟨v,h2,hω⟩ := hω
  by_cases h : D.wO ∈ v.asIdeal
  · refine ⟨move D.flipZ v,?_,(not_congr (D.two_flip v h2).1).mpr hω,
      (not_congr (D.two_flip v h2).2).mpr (not_not.mpr h)⟩
    rw [move_mem,map_ofNat]
    exact h2
  · exact ⟨v,h2,hω,h⟩

def dyPlace (k : Fin 4) : Place B :=
  let v := D.dy_origin.choose
  let v' := move D.flipZ v
  ![v,move D.j v',move D.j v,v'] k

theorem dyPlace_spec (k : Fin 4) :
    (2:𝓞 B) ∈ (D.dyPlace k).asIdeal ∧
    (D.omegaO ∈ (D.dyPlace k).asIdeal ↔ k=1 ∨ k=2) ∧
    (D.wO ∈ (D.dyPlace k).asIdeal ↔ k=1 ∨ k=3) := by
  let v := D.dy_origin.choose
  obtain ⟨h2,ho,hw⟩ : (2:𝓞 B) ∈ v.asIdeal ∧ D.omegaO ∉ v.asIdeal ∧ D.wO ∉ v.asIdeal :=
    D.dy_origin.choose_spec
  have h2' : (2:𝓞 B) ∈ (move D.flipZ v).asIdeal := by rw [move_mem,map_ofNat]; exact h2
  obtain ⟨hf,hf'⟩ := D.two_flip v h2
  obtain ⟨hj,hj'⟩ := D.two_j v h2
  obtain ⟨h,h'⟩ := D.two_j (move D.flipZ v) h2'
  have hj2 (x : Place B) : (2:𝓞 B) ∈ (move D.j x).asIdeal ↔ (2:𝓞 B) ∈ x.asIdeal := by
    rw [move_mem,map_ofNat]
  fin_cases k <;> simp [dyPlace,← show v = D.dy_origin.choose from rfl,h,h',hj,hj',hf,hf',
    hj2,h2,ho,hw,h2']

theorem j_dyPlace (k : Fin 4) :
    D.j • (D.dyPlace k).asIdeal = (D.dyPlace (k+2)).asIdeal := by
  rw [← D.j_move]
  fin_cases k
  · rfl
  · exact congrArg HeightOneSpectrum.asIdeal (D.j_move_twice _)
  · exact congrArg HeightOneSpectrum.asIdeal (D.j_move_twice _)
  · rfl

theorem dyPlace_injective : Function.Injective D.dyPlace := by
  intro k l h
  have hk := D.dyPlace_spec k
  rw [h] at hk
  have h1 := hk.2.1.symm.trans (D.dyPlace_spec l).2.1
  have h2 := hk.2.2.symm.trans (D.dyPlace_spec l).2.2
  exact (by decide : ∀ k l : Fin 4, ((k=1 ∨ k=2) ↔ (l=1 ∨ l=2)) →
    ((k=1 ∨ k=3) ↔ (l=1 ∨ l=3)) → k = l) k l h1 h2

theorem dyPlace_norm (k : Fin 4) : (D.dyPlace k).asIdeal.absNorm = 2 := by
  have h := D.norm_at (by decide) D.type_two (D.dyPlace k)
  norm_num at h
  exact h.mp (D.dyPlace_spec k).1

theorem dyPlace_exhaust (v : Place B) (h : v.asIdeal.absNorm = 2) :
    ∃ k, D.dyPlace k = v := by
  let f : Fin 4 → PrimeNormFiber B 2 := fun k => ⟨_,D.dyPlace_norm k⟩
  have hinj : Function.Injective f :=
    fun _ _ h => D.dyPlace_injective (congrArg Subtype.val h)
  have hsur : Function.Surjective f :=
    ((Nat.bijective_iff_injective_and_card f).mpr ⟨hinj,by
      rw [Nat.card_fin]; exact D.count_two.symm⟩).surjective
  obtain ⟨k,hk⟩ := hsur ⟨v,h⟩
  exact ⟨k,congrArg Subtype.val hk⟩

end Data
end UnitDistance.MixedTower.Base
