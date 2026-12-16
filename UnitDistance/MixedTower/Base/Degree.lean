module

public import UnitDistance.MixedTower.Base.Integers
public import UnitDistance.Sqrt241.Genus.Frobenius
public import UnitDistance.Octic.Analytic.Euler

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-!
# Exact degree and all eight automorphisms

The ideal of 3 has ramification index at least four, since z⁴ = −15.
Its residue field contains a square root of −1, forcing degree at
least two. This proves the sharp lower bound eight without any
irreducibility test.
-/

noncomputable section
open NumberField UnitDistance.NumberFieldAnalysis UnitDistance.Sqrt241.Genus
namespace UnitDistance.MixedTower.Base

abbrev Signs := Bool × Bool × Bool

def sgn {R : Type*} [Neg R] (b : Bool) (x : R) : R := if b then -x else x

theorem exists_sign {R : Type*} [CommRing R] [IsDomain R] {a b : R}
    (h : a^2 = b^2) : ∃ d : Bool, a = sgn d b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

/-- Choose three signs for any pair of frames in the same domain. -/
theorem frame_signs {R : Type*} [CommRing R] [IsDomain R]
    {i r u v i' r' u' v' : R} (h : Sieve.Frame i r u v) (h' : Sieve.Frame i' r' u' v') :
    ∃ s : Signs, i' = sgn s.1 i ∧ r' = sgn s.2.1 r ∧
      u' = sgn s.2.2 (if s.2.1 then v else u) := by
  obtain ⟨a,ha⟩ := exists_sign (h'.i_sq.trans h.i_sq.symm)
  obtain ⟨b,hb⟩ := exists_sign (h'.r_sq.trans h.r_sq.symm)
  have hu : u'^2 = (if b then v else u)^2 := by
    rw [h'.u_sq,hb]
    cases b <;> simp [sgn,h.u_sq,h.v_sq,sub_eq_add_neg]
  obtain ⟨c,hc⟩ := exists_sign hu
  exact ⟨(a,b,c),ha,hb,hc⟩

namespace Data

variable {B : Type} [Field B] [NumberField B] (D : Data B)

theorem aut_signs (σ : Gal(B/ℚ)) :
    ∃ s : Signs, σ D.i = sgn s.1 D.i ∧ σ D.r = sgn s.2.1 D.r ∧
      σ D.u = sgn s.2.2 (if s.2.1 then D.v else D.u) :=
  frame_signs D.frame (D.frame.map σ.toRingEquiv.toRingHom)

def signs (σ : Gal(B/ℚ)) := (D.aut_signs σ).choose

theorem signs_spec (σ : Gal(B/ℚ)) :
    σ D.i = sgn (D.signs σ).1 D.i ∧ σ D.r = sgn (D.signs σ).2.1 D.r ∧
      σ D.u = sgn (D.signs σ).2.2 (if (D.signs σ).2.1 then D.v else D.u) :=
  (D.aut_signs σ).choose_spec

theorem signs_injective : Function.Injective D.signs := by
  intro σ τ h
  obtain ⟨hi,_,hu⟩ := D.signs_spec σ
  rw [h] at hi hu
  exact D.ext_aut (hi.trans (D.signs_spec τ).1.symm) (hu.trans (D.signs_spec τ).2.2.symm)

include D

theorem degree_le : Module.finrank ℚ B ≤ 8 := by
  have := D.galois
  rw [← IsGalois.card_aut_eq_finrank]
  simpa [Signs,Nat.card_prod] using Nat.card_le_card_of_injective D.signs D.signs_injective

theorem ef_le (p : ℕ) [Fact p.Prime] :
    (rationalPrimeIdeal p).ramificationIdxIn (𝓞 B) *
      (rationalPrimeIdeal p).inertiaDegIn (𝓞 B) ≤ Module.finrank ℚ B := by
  have := D.galois
  rw [← IsGalois.card_aut_eq_finrank]
  obtain ⟨P,_,_⟩ := exists_prime_liesOver B p
  exact ramificationIdxIn_mul_inertiaDegIn_le P _ (Subgroup.card_le_card_group _)

theorem four_le_e_three :
    4 ≤ (rationalPrimeIdeal 3).ramificationIdxIn (𝓞 B) := by
  have := D.galois
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨P,hP,_⟩ := exists_prime_liesOver B 3
  apply le_ramificationIdxIn_of_mem_pow P 4
  have h : (3 : 𝓞 B) ∈ P := by simpa using (intCast_mem_iff (p := 3) P 3).mpr (dvd_refl _)
  have hz : D.zO ∈ P := by
    apply hP.mem_of_pow_mem 4
    rw [D.zO_four,show (-15 : 𝓞 B) = -5 * 3 by ring]
    exact P.mul_mem_left _ h
  have h3 : (3 : 𝓞 B) = 16 * D.zO^4 + 3 * 3^4 := by rw [D.zO_four]; ring
  norm_num
  exact h3.symm ▸ (P^4).add_mem ((P^4).mul_mem_left 16 (Ideal.pow_mem_pow hz 4))
    ((P^4).mul_mem_left 3 (Ideal.pow_mem_pow h 4))

theorem two_le_f {p : ℕ} [Fact p.Prime] (hp : ¬ (p : ℤ) ∣ 2)
    (hi : D.iO^p = -D.iO) : 2 ≤ (rationalPrimeIdeal p).inertiaDegIn (𝓞 B) := by
  have := D.galois
  have h0 := Ideal.inertiaDegIn_ne_zero Gal(B/ℚ) (p := rationalPrimeIdeal p) (B := 𝓞 B)
  by_contra! h
  have hf : (rationalPrimeIdeal p).inertiaDegIn (𝓞 B) = 1 := by omega
  obtain ⟨P,_,_⟩ := exists_prime_liesOver B p
  have hmem := pow_prime_pow_sub_mem (p := p) P D.iO 1
  rw [hf,mul_one,pow_one,hi] at hmem
  have he : (2 : 𝓞 B) = D.iO * (-D.iO - D.iO) := by linear_combination 2 * D.iO_sq
  apply hp
  apply (intCast_mem_iff (p := p) P 2).mp
  norm_num
  rw [he]
  exact P.mul_mem_left _ hmem

theorem two_le_f_three : 2 ≤ (rationalPrimeIdeal 3).inertiaDegIn (𝓞 B) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply D.two_le_f (by decide)
  rw [pow_succ,D.iO_sq,neg_one_mul]

theorem degree : Module.finrank ℚ B = 8 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact le_antisymm D.degree_le ((Nat.mul_le_mul D.four_le_e_three D.two_le_f_three).trans
    (D.ef_le 3))

theorem type_three : Octic.LocalType B 3 4 2 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h := (D.ef_le 3).trans D.degree_le
  have he := D.four_le_e_three
  have hf := D.two_le_f_three
  constructor
  · have := (Nat.mul_le_mul_left _ hf).trans h
    omega
  · have := (Nat.mul_le_mul_right _ he).trans h
    omega

theorem signs_bijective : Function.Bijective D.signs := by
  have := D.galois
  apply (Nat.bijective_iff_injective_and_card _).mpr
  exact ⟨D.signs_injective,by rw [IsGalois.card_aut_eq_finrank,D.degree]; simp [Signs]⟩

def autEquiv : Gal(B/ℚ) ≃ Signs := Equiv.ofBijective D.signs D.signs_bijective

def aut (s : Signs) := D.autEquiv.symm s

theorem aut_spec (s : Signs) :
    D.aut s D.i = sgn s.1 D.i ∧ D.aut s D.r = sgn s.2.1 D.r ∧
      D.aut s D.u = sgn s.2.2 (if s.2.1 then D.v else D.u) := by
  have := D.signs_spec (D.aut s)
  rwa [show D.signs (D.aut s) = s from D.autEquiv.apply_symm_apply s] at this

/-- Complex conjugation for the embedding chosen in `exists_data`. -/
def j : Gal(B/ℚ) := D.aut (true,false,false)

theorem j_i : D.j D.i = -D.i := (D.aut_spec (true,false,false)).1
theorem j_r : D.j D.r = D.r := (D.aut_spec (true,false,false)).2.1
theorem j_u : D.j D.u = D.u := (D.aut_spec (true,false,false)).2.2

theorem j_v : D.j D.v = -D.v := by
  apply mul_left_cancel₀ D.u_ne
  calc
    D.u * D.j D.v = D.j (D.u * D.v) := by rw [map_mul,D.j_u]
    _ = D.u * -D.v := by rw [D.uv,map_mul,map_mul,map_ofNat,D.j_i,D.j_r,mul_neg D.u,D.uv]; ring

theorem j_sq : D.j ^ 2 = 1 := by
  apply D.ext_aut <;> simp [sq,D.j_i,D.j_u]

theorem j_conj (s : B →ₐ[ℚ] ℂ) (hi : s D.i = Complex.I) (hu : s D.u = realU) (x : B) :
    s (D.j x) = star (s x) := by
  have hx : x ∈ IntermediateField.adjoin ℚ ({D.i,D.u} : Set B) := D.gen.symm ▸
    IntermediateField.mem_top
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    simp at hx
    rcases hx with rfl | rfl
    · simp [D.j_i,hi]
    · simp [D.j_u,hu]
  | algebraMap x => simp
  | add x y _ _ a b => simp only [map_add,star_add,a,b]
  | mul x y _ _ a b => simp only [map_mul,star_mul,a,b,mul_comm]
  | inv x _ a => simp only [map_inv₀,star_inv₀,a]

end Data
end UnitDistance.MixedTower.Base
