module

public import UnitDistance.MixedTower.Base.Degree

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-!
# Reduction away from 30

Every frame in the prime field lifts to a place of residue degree one.
The signed conjugates stay distinct in residue characteristic p > 5.
-/

noncomputable section
open NumberField UnitDistance.NumberFieldAnalysis UnitDistance.Sqrt241.Genus
open scoped Pointwise
namespace UnitDistance.MixedTower.Base

variable {B : Type} [Field B] [NumberField B]

def onO (σ : Gal(B/ℚ)) : 𝓞 B →+* 𝓞 B :=
  MulSemiringAction.toRingHom _ _ σ

@[simp] theorem coe_onO (σ : Gal(B/ℚ)) (x : 𝓞 B) : (onO σ x : B) = σ x := rfl

theorem onO_mul (σ τ : Gal(B/ℚ)) (x : 𝓞 B) : onO (σ * τ) x = onO σ (onO τ x) := rfl

omit [NumberField B] in
theorem residue_char {p : ℕ} (P : Ideal (𝓞 B)) [P.LiesOver (rationalPrimeIdeal p)] :
    CharP (𝓞 B ⧸ P) p := by
  constructor
  intro n
  rw [← map_natCast (Ideal.Quotient.mk P),Ideal.Quotient.eq_zero_iff_mem]
  exact_mod_cast intCast_mem_iff (p := p) P n

theorem residue_fixed (P : Ideal (𝓞 B)) {σ : Gal(B/ℚ)}
    (hσ : σ ∈ MulAction.stabilizer Gal(B/ℚ) P) (x : 𝓞 B)
    (h : ∃ n : ℤ, Ideal.Quotient.mk P x = n) :
    Ideal.Quotient.mk P (onO σ x) = Ideal.Quotient.mk P x := by
  obtain ⟨n,hn⟩ := h
  rw [hn,← map_intCast (Ideal.Quotient.mk P),Ideal.Quotient.eq]
  rw [← map_intCast (Ideal.Quotient.mk P),Ideal.Quotient.eq] at hn
  have hmem := Ideal.smul_mem_pointwise_smul σ _ P hn
  rw [MulAction.mem_stabilizer_iff.mp hσ] at hmem
  change onO σ (x - n) ∈ P at hmem
  rwa [map_sub,map_intCast] at hmem

theorem fixed_of_split (P : Ideal (𝓞 B)) [hP : P.IsPrime] {σ : Gal(B/ℚ)}
    (hσ : σ ∈ MulAction.stabilizer Gal(B/ℚ) P) (x : 𝓞 B) (m n : ℤ)
    (h : (x-m)*(x-n) ∈ P) : Ideal.Quotient.mk P (onO σ x) = Ideal.Quotient.mk P x := by
  apply residue_fixed P hσ
  rcases hP.mem_or_mem h with h|h
  · exact ⟨m, by rw [← map_intCast (Ideal.Quotient.mk P),Ideal.Quotient.eq]; exact h⟩
  · exact ⟨n, by rw [← map_intCast (Ideal.Quotient.mk P),Ideal.Quotient.eq]; exact h⟩

variable {R : Type*} [CommRing R] [IsDomain R]

omit [NumberField B] in
theorem eq_of_residue_sq (f : 𝓞 B →+* R) (h2 : (2 : R) ≠ 0) {x y : 𝓞 B}
    (hs : x^2 = y^2) (h : f x = f y) (h0 : f y ≠ 0) : x = y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with e|e
  · exact e
  · rw [e,map_neg] at h
    exact False.elim ((mul_ne_zero h2 h0) (by linear_combination -h))

omit [IsDomain R] in
theorem small_nonzero {p : ℕ} [CharP R p] {m : ℕ} (hm : 0 < m) (hl : m < p) :
    (m : R) ≠ 0 := by
  rw [Ne,CharP.cast_eq_zero_iff R p]
  exact Nat.not_dvd_of_pos_of_lt hm hl

theorem frame_nonzero {p : ℕ} [CharP R p] (hp : 5 < p)
    {i r u v : R} (h : Sieve.Frame i r u v) :
    i ≠ 0 ∧ r ≠ 0 ∧ u ≠ 0 ∧ v ≠ 0 := by
  have h3 : (3 : R) ≠ 0 := by
    exact_mod_cast small_nonzero (R := R) (p := p) (m := 3) (by decide) (by omega)
  have h5 : (5 : R) ≠ 0 := by
    exact_mod_cast small_nonzero (R := R) (p := p) (m := 5) (by decide) hp
  have hi : i ≠ 0 := by intro e; have := h.i_sq; simp [e] at this
  have hr : r ≠ 0 := by
    intro e
    have h15 := h.r_sq
    rw [e,zero_pow (by decide),show (15 : R) = 3*5 by ring] at h15
    exact mul_ne_zero h3 h5 h15.symm
  have hu : u * v ≠ 0 := h.uv ▸ mul_ne_zero (mul_ne_zero h3 hi) hr
  exact ⟨hi,hr,left_ne_zero_of_mul hu,right_ne_zero_of_mul hu⟩

namespace Data
variable (D : Data B)
include D

theorem eq_of_residue {p : ℕ} [CharP R p] (hp : 5 < p) (f : 𝓞 B →+* R)
    (σ τ : Gal(B/ℚ)) (hi : f (onO σ D.iO) = f (onO τ D.iO))
    (hr : f (onO σ D.rO) = f (onO τ D.rO)) (hu : f (onO σ D.uO) = f (onO τ D.uO)) :
    σ = τ := by
  obtain ⟨hi0,hr0,hu0,_⟩ := frame_nonzero hp (D.frameO.map (f.comp (onO τ)))
  have h2 : (2 : R) ≠ 0 := by
    exact_mod_cast small_nonzero (R := R) (p := p) (m := 2) (by decide) (by omega)
  have a := D.frameO.map (onO σ)
  have b := D.frameO.map (onO τ)
  have i := eq_of_residue_sq f h2 (a.i_sq.trans b.i_sq.symm) hi hi0
  have r := eq_of_residue_sq f h2 (a.r_sq.trans b.r_sq.symm) hr hr0
  have u := eq_of_residue_sq f h2 (by rw [a.u_sq,b.u_sq,r]) hu hu0
  exact D.ext_aut (congrArg (fun x : 𝓞 B => (x : B)) i) (congrArg (fun x : 𝓞 B => (x : B)) u)

theorem unramified {p : ℕ} [Fact p.Prime] (hp : 5 < p) :
    (rationalPrimeIdeal p).ramificationIdxIn (𝓞 B) = 1 := by
  have := D.galois
  obtain ⟨P,_,_⟩ := exists_prime_liesOver B p
  have := residue_char (p := p) P
  apply ramificationIdxIn_eq_one_of_inertia P
  intro σ hσ
  rw [Ideal.mem_inertia] at hσ
  apply D.eq_of_residue hp (Ideal.Quotient.mk P)
  all_goals rw [Ideal.Quotient.eq]; exact hσ _

theorem lift_frame {p : ℕ} [CharP R p] (hp : 5 < p)
    (f : 𝓞 B →+* R) {i r u v : R} (h : Sieve.Frame i r u v) :
    ∃ σ : Gal(B/ℚ), f (onO σ D.iO) = i ∧ f (onO σ D.rO) = r ∧
      f (onO σ D.uO) = u ∧ f (onO σ D.vO) = v := by
  obtain ⟨⟨a,b,c⟩,hi,hr,hu⟩ := frame_signs (D.frameO.map f) h
  let σ := D.aut (a,b,c)
  obtain ⟨hi',hr',hu'⟩ := D.aut_spec (a,b,c)
  have ai : onO σ D.iO = sgn a D.iO := by
    apply RingOfIntegers.ext
    cases a <;> exact hi'
  have ar : onO σ D.rO = sgn b D.rO := by
    apply RingOfIntegers.ext
    cases b <;> exact hr'
  have au : onO σ D.uO = sgn c (if b then D.vO else D.uO) := by
    apply RingOfIntegers.ext
    cases b <;> cases c <;> exact hu'
  have ei : f (onO σ D.iO) = i := by rw [ai,hi]; cases a <;> simp [sgn]
  have er : f (onO σ D.rO) = r := by rw [ar,hr]; cases b <;> simp [sgn]
  have eu : f (onO σ D.uO) = u := by rw [au,hu]; cases b <;> cases c <;> simp [sgn]
  refine ⟨σ,ei,er,eu,?_⟩
  apply mul_left_cancel₀ (frame_nonzero hp h).2.2.1
  have e := ((D.frameO.map (onO σ)).map f).uv
  rw [ei,er,eu] at e
  exact e.trans h.uv.symm

theorem split_of_frame {p : ℕ} [Fact p.Prime] (hp : 5 < p)
    {i r u v : ZMod p} (h : Sieve.Frame i r u v) : Octic.LocalType B p 1 1 := by
  have := D.galois
  obtain ⟨P,_,_⟩ := exists_prime_liesOver B p
  have := residue_char (p := p) P
  let g := ZMod.castHom (dvd_refl p) (𝓞 B ⧸ P)
  let f := Ideal.Quotient.mk P
  obtain ⟨τ,hi,hr,hu,_⟩ := D.lift_frame hp f (h.map g)
  refine ⟨D.unramified hp,Nat.eq_one_of_dvd_one ?_⟩
  apply inertiaDegIn_dvd_of_stab_pow P
  intro σ hσ
  rw [pow_one]
  apply mul_right_cancel (b := τ)
  rw [one_mul]
  apply D.eq_of_residue hp f
  all_goals
    rw [onO_mul]
    apply residue_fixed P hσ
    first
    | obtain ⟨n,rfl⟩ := ZMod.intCast_surjective i; exact ⟨n,hi.trans (map_intCast g n)⟩
    | obtain ⟨n,rfl⟩ := ZMod.intCast_surjective r; exact ⟨n,hr.trans (map_intCast g n)⟩
    | obtain ⟨n,rfl⟩ := ZMod.intCast_surjective u; exact ⟨n,hu.trans (map_intCast g n)⟩

theorem reduction {p : ℕ} [hp : Fact p.Prime] (hl : 5 < p)
    {i r u v : ZMod p} (h : Sieve.Frame i r u v) :
    ∃ f : 𝓞 B →+* ZMod p, f D.iO = i ∧ f D.rO = r ∧ f D.uO = u ∧ f D.vO = v := by
  have := D.galois
  obtain ⟨P,_,_⟩ := exists_prime_liesOver B p
  have := isMaximal_of_liesOver (p := p) P
  let _ : Fintype (𝓞 B ⧸ P) := Fintype.ofFinite _
  have hc : Fintype.card (𝓞 B ⧸ P) = p := by
    rw [Fintype.card_eq_nat_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
      ← Ideal.pow_inertiaDeg p P, ← Ideal.inertiaDegIn_eq_inertiaDeg (rationalPrimeIdeal p) P
        Gal(B/ℚ), (D.split_of_frame hl h).2, pow_one]
  let f := (ZMod.ringEquivOfPrime (𝓞 B ⧸ P) hp.out hc).symm.toRingHom.comp (Ideal.Quotient.mk P)
  obtain ⟨σ,hσ⟩ := D.lift_frame hl f h
  exact ⟨f.comp (onO σ),hσ⟩

end Data
end UnitDistance.MixedTower.Base
