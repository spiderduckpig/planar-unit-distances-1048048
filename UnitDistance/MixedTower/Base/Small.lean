module

public import UnitDistance.MixedTower.Base.Residue

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-!
# Local types at two, five and seven

At two the reductions of ω and w satisfy x² = x. Thus two elements
of a decomposition group agreeing on i must also agree on ω and w.
At five, i already splits. At seven, r splits, so decomposition
group elements have exponent two.
-/

noncomputable section
open NumberField UnitDistance.NumberFieldAnalysis UnitDistance.Sqrt241.Genus
open scoped Pointwise
namespace UnitDistance.MixedTower.Base

variable {B : Type} [Field B] [NumberField B]

omit [NumberField B] in
theorem equal_dyadic_roots (P : Ideal (𝓞 B)) [P.IsPrime] (h2 : (2 : 𝓞 B) ∈ P)
    {x y t m : 𝓞 B} (hx : x^2 = t*x + m) (hy : y^2 = t*y + m)
    (ht : t - 1 ∈ P) (h : Ideal.Quotient.mk P x = Ideal.Quotient.mk P y) : x = y := by
  have he : (x - y) * (x + y - t) = 0 := by linear_combination hx - hy
  rcases mul_eq_zero.mp he with he | he
  · exact sub_eq_zero.mp he
  rw [Ideal.Quotient.eq] at h
  have hm : (1 : 𝓞 B) ∈ P := by
    have eq : 1 = (x-y) + 2*y - (t-1) := by linear_combination -he
    rw [eq]
    exact P.sub_mem (P.add_mem h (P.mul_mem_right _ h2)) ht
  exact False.elim ((inferInstance : P.IsPrime).ne_top ((Ideal.eq_top_iff_one _).mpr hm))

namespace Data
variable (D : Data B)
include D

theorem e_two : 2 ≤ (rationalPrimeIdeal 2).ramificationIdxIn (𝓞 B) := by
  have := D.galois
  obtain ⟨P,hP,_⟩ := exists_prime_liesOver B 2
  apply le_ramificationIdxIn_of_mem_pow P
  have h : (2 : 𝓞 B) ∈ P := by simpa using (intCast_mem_iff (p := 2) P 2).mpr (dvd_refl _)
  have hπ : 1 + D.iO ∈ P := by
    apply hP.mem_of_pow_mem 2
    rw [show (1 + D.iO)^2 = 2 * D.iO by linear_combination D.iO_sq]
    exact P.mul_mem_right _ h
  have he : (2 : 𝓞 B) = -D.iO * (1 + D.iO)^2 := by linear_combination (2+D.iO) * D.iO_sq
  norm_num
  rw [he]
  exact (P^2).mul_mem_left _ (Ideal.pow_mem_pow hπ 2)

theorem dyadic_stabilizer (P : Ideal (𝓞 B)) [hP : P.IsPrime]
    [P.LiesOver (rationalPrimeIdeal 2)] {σ τ : Gal(B/ℚ)}
    (hσ : σ ∈ MulAction.stabilizer Gal(B/ℚ) P)
    (hτ : τ ∈ MulAction.stabilizer Gal(B/ℚ) P) (hi : σ D.i = τ D.i) : σ = τ := by
  have h2 : (2 : 𝓞 B) ∈ P := by simpa using (intCast_mem_iff (p := 2) P 2).mpr (dvd_refl _)
  have hπ : 1 + D.iO ∈ P := by
    apply hP.mem_of_pow_mem 2
    rw [show (1 + D.iO)^2 = 2 * D.iO by linear_combination D.iO_sq]
    exact P.mul_mem_right _ h2
  have hω : (D.omegaO - (0 : ℤ)) * (D.omegaO - (1 : ℤ)) ∈ P := by
    norm_num
    rw [show D.omegaO * (D.omegaO - 1) = -2*2 by linear_combination D.omegaO_sq]
    exact P.mul_mem_left _ h2
  have hw : (D.wO - (0 : ℤ)) * (D.wO - (1 : ℤ)) ∈ P := by
    norm_num
    rw [show D.wO * (D.wO - 1) =
      (1 + D.iO) * (D.omegaO * (D.wO-1)) + 2 * D.iO by linear_combination D.wO_sq]
    exact P.add_mem (P.mul_mem_right _ hπ) (P.mul_mem_right _ h2)
  have hiO : onO σ D.iO = onO τ D.iO := RingOfIntegers.ext hi
  have ho : onO σ D.omegaO = onO τ D.omegaO := by
    apply equal_dyadic_roots P h2 (t := 1) (m := -4)
    · simpa [map_ofNat,sub_eq_add_neg] using congrArg (onO σ) D.omegaO_sq
    · simpa [map_ofNat,sub_eq_add_neg] using congrArg (onO τ) D.omegaO_sq
    · simp
    · rw [fixed_of_split P hσ _ _ _ hω,fixed_of_split P hτ _ _ _ hω]
  have hw' : onO σ D.wO = onO τ D.wO := by
    apply equal_dyadic_roots P h2 (t := 1 + (1 + onO τ D.iO)*onO τ D.omegaO)
      (m := 2*onO τ D.iO - (1 + onO τ D.iO)*onO τ D.omegaO)
    · simpa [map_ofNat,hiO,ho] using congrArg (onO σ) D.wO_sq
    · simpa [map_ofNat] using congrArg (onO τ) D.wO_sq
    · rw [add_sub_cancel_left]
      apply P.mul_mem_right
      have hmem := Ideal.smul_mem_pointwise_smul τ _ P hπ
      rw [MulAction.mem_stabilizer_iff.mp hτ] at hmem
      change onO τ (1 + D.iO) ∈ P at hmem
      rwa [map_add,map_one] at hmem
    · rw [fixed_of_split P hσ _ _ _ hw,fixed_of_split P hτ _ _ _ hw]
  apply D.ext_z hi
  have eo : σ D.omega = τ D.omega := congrArg (fun x : 𝓞 B => (x : B)) ho
  have ew : σ D.w = τ D.w := congrArg (fun x : 𝓞 B => (x : B)) hw'
  rw [show D.z = 2*D.w - 1 - (1+D.i)*D.omega by unfold w; ring]
  simp only [map_sub,map_mul,map_add,map_one,map_ofNat,ew,eo,hi]

theorem type_two : Octic.LocalType B 2 2 1 := by
  have := D.galois
  obtain ⟨P,_,_⟩ := exists_prime_liesOver B 2
  have h := ramificationIdxIn_mul_inertiaDegIn_le (p := 2) P 2 (by
    let f : MulAction.stabilizer Gal(B/ℚ) P → Bool := fun σ => (D.signs σ).1
    have hinj : Function.Injective f := by
      intro σ τ he
      apply Subtype.ext
      apply D.dyadic_stabilizer P σ.2 τ.2
      rw [(D.signs_spec σ).1,(D.signs_spec τ).1,show (D.signs σ).1 = (D.signs τ).1 from he]
    simpa using Nat.card_le_card_of_injective f hinj)
  have he := D.e_two
  have hf := Ideal.inertiaDegIn_ne_zero Gal(B/ℚ) (p := rationalPrimeIdeal 2) (B := 𝓞 B)
  have hf1 := (Nat.mul_le_mul_right _ he).trans h
  have he1 := (Nat.mul_le_mul_left _ (Nat.pos_of_ne_zero hf)).trans h
  constructor <;> omega

theorem e_five : 4 ≤ (rationalPrimeIdeal 5).ramificationIdxIn (𝓞 B) := by
  have := D.galois
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨P,hP,_⟩ := exists_prime_liesOver B 5
  apply le_ramificationIdxIn_of_mem_pow P 4
  have h : (5 : 𝓞 B) ∈ P := by simpa using (intCast_mem_iff (p := 5) P 5).mpr (dvd_refl _)
  have hz : D.zO ∈ P := by
    apply hP.mem_of_pow_mem 4
    rw [D.zO_four,show (-15 : 𝓞 B) = -3 * 5 by ring]
    exact P.mul_mem_left _ h
  have h5 : (5 : 𝓞 B) = 83 * D.zO^4 + 2 * 5^4 := by rw [D.zO_four]; ring
  norm_num
  exact h5.symm ▸ (P^4).add_mem ((P^4).mul_mem_left 83 (Ideal.pow_mem_pow hz 4))
    ((P^4).mul_mem_left 2 (Ideal.pow_mem_pow h 4))

theorem fix_i_five (P : Ideal (𝓞 B)) [P.IsPrime] [P.LiesOver (rationalPrimeIdeal 5)]
    {σ : Gal(B/ℚ)} (hσ : σ ∈ MulAction.stabilizer Gal(B/ℚ) P) : σ D.i = D.i := by
  have h5 : (5 : 𝓞 B) ∈ P := by simpa using (intCast_mem_iff (p := 5) P 5).mpr (dvd_refl _)
  have h : (D.iO - (2 : ℤ))*(D.iO - (-2 : ℤ)) ∈ P := by
    push_cast
    rw [show (D.iO - 2)*(D.iO - -2) = -5 by linear_combination D.iO_sq]
    exact P.neg_mem h5
  let f := Ideal.Quotient.mk P
  have := residue_char (p := 5) P
  have h2 : (2 : 𝓞 B ⧸ P) ≠ 0 := by
    exact_mod_cast small_nonzero (R := 𝓞 B ⧸ P) (p := 5) (m := 2) (by decide) (by decide)
  have h0 : f D.iO ≠ 0 := by
    intro he
    have := (D.frameO.map f).i_sq
    simp [he] at this
  have e := eq_of_residue_sq f h2 ((D.frameO.map (onO σ)).i_sq.trans D.iO_sq.symm)
    (fixed_of_split P hσ _ _ _ h) h0
  exact congrArg (fun x : 𝓞 B => (x : B)) e

theorem type_five : Octic.LocalType B 5 4 1 := by
  have := D.galois
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨P,_,_⟩ := exists_prime_liesOver B 5
  have h := ramificationIdxIn_mul_inertiaDegIn_le (p := 5) P 4 (by
    let f : MulAction.stabilizer Gal(B/ℚ) P → Bool × Bool := fun σ => (D.signs σ).2
    have hinj : Function.Injective f := by
      intro σ τ he
      apply Subtype.ext
      apply D.ext_aut
      · rw [D.fix_i_five P σ.2,D.fix_i_five P τ.2]
      · rw [(D.signs_spec σ).2.2,(D.signs_spec τ).2.2,
          show (D.signs σ).2 = (D.signs τ).2 from he]
    simpa using Nat.card_le_card_of_injective f hinj)
  have he := D.e_five
  have hf := Ideal.inertiaDegIn_ne_zero Gal(B/ℚ) (p := rationalPrimeIdeal 5) (B := 𝓞 B)
  have hf1 := (Nat.mul_le_mul_right _ he).trans h
  have he1 := (Nat.mul_le_mul_left _ (Nat.pos_of_ne_zero hf)).trans h
  constructor <;> omega

theorem fix_r_seven (P : Ideal (𝓞 B)) [P.IsPrime] [P.LiesOver (rationalPrimeIdeal 7)]
    {σ : Gal(B/ℚ)} (hσ : σ ∈ MulAction.stabilizer Gal(B/ℚ) P) : σ D.r = D.r := by
  have h7 : (7 : 𝓞 B) ∈ P := by simpa using (intCast_mem_iff (p := 7) P 7).mpr (dvd_refl _)
  have h : (D.rO - (1 : ℤ))*(D.rO - (-1 : ℤ)) ∈ P := by
    push_cast
    rw [show (D.rO - 1)*(D.rO - -1) = 2*7 by linear_combination D.rO_sq]
    exact P.mul_mem_left _ h7
  let f := Ideal.Quotient.mk P
  have := residue_char (p := 7) P
  have h2 : (2 : 𝓞 B ⧸ P) ≠ 0 := by
    exact_mod_cast small_nonzero (R := 𝓞 B ⧸ P) (p := 7) (m := 2) (by decide) (by decide)
  have h0 := (frame_nonzero (p := 7) (by decide) (D.frameO.map f)).2.1
  have e := eq_of_residue_sq f h2 ((D.frameO.map (onO σ)).r_sq.trans D.rO_sq.symm)
    (fixed_of_split P hσ _ _ _ h) h0
  exact congrArg (fun x : 𝓞 B => (x : B)) e

theorem type_seven : Octic.LocalType B 7 1 2 := by
  have := D.galois
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hl : 2 ≤ (rationalPrimeIdeal 7).inertiaDegIn (𝓞 B) := by
    apply D.two_le_f (by decide)
    rw [show 7 = 2 * 3 + 1 by decide,pow_succ,pow_mul,D.iO_sq]
    ring
  refine ⟨D.unramified (by decide),le_antisymm (Nat.le_of_dvd (by decide) ?_) hl⟩
  obtain ⟨P,_,_⟩ := exists_prime_liesOver B 7
  apply inertiaDegIn_dvd_of_stab_pow P
  intro σ hσ
  have hi : (σ D.i)^2 = D.i^2 := by rw [← map_pow,D.i_sq,map_neg,map_one]
  have hu : (σ D.u)^2 = D.u^2 := by
    rw [← map_pow,D.u_sq,map_add,map_mul,map_ofNat,map_ofNat,D.fix_r_seven P hσ]
  apply D.ext_aut
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi with e|e <;> simp [sq,e]
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu with e|e <;> simp [sq,e]

theorem j_moves_two (P : Ideal (𝓞 B)) [hP : P.IsPrime] [P.LiesOver (rationalPrimeIdeal 2)] :
    D.j • P ≠ P := by
  intro hj
  have h2 : (2 : 𝓞 B) ∈ P := by simpa using (intCast_mem_iff (p := 2) P 2).mpr (dvd_refl _)
  have hω : (D.omegaO - (0 : ℤ)) * (D.omegaO - (1 : ℤ)) ∈ P := by
    norm_num
    rw [show D.omegaO * (D.omegaO - 1) = -2*2 by linear_combination D.omegaO_sq]
    exact P.mul_mem_left _ h2
  have he : onO D.j D.omegaO = 1 - D.omegaO := by
    apply RingOfIntegers.ext
    simp only [coe_onO,map_sub,map_one,coe_omegaO,omega,D.z_sq,map_div₀,map_mul,map_neg,
      D.j_i,D.j_r,map_ofNat]
    ring
  have h := fixed_of_split P (MulAction.mem_stabilizer_iff.mpr hj) _ _ _ hω
  rw [he,Ideal.Quotient.eq] at h
  have hm : (1 : 𝓞 B) ∈ P := by
    convert P.add_mem h (P.mul_mem_right D.omegaO h2) using 1
    ring
  exact hP.ne_top ((Ideal.eq_top_iff_one _).mpr hm)

theorem j_moves_five (P : Ideal (𝓞 B)) [P.IsPrime] [P.LiesOver (rationalPrimeIdeal 5)] :
    D.j • P ≠ P := by
  intro hj
  have h := D.fix_i_five P (MulAction.mem_stabilizer_iff.mpr hj)
  rw [D.j_i] at h
  exact mul_ne_zero (by norm_num : (2 : B) ≠ 0) D.i_ne (by linear_combination -h)

end Data
end UnitDistance.MixedTower.Base
