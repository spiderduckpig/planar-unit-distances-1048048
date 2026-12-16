module

public import UnitDistance.MixedTower.Base.Elementary

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-!
# Closure of the elementary layer under conjugation of the frame
-/

noncomputable section
open NumberField IsDedekindDomain UnitDistance.MixedTower.Sieve
namespace UnitDistance.MixedTower.Base.Data

variable {B : Type} [Field B] [NumberField B] (D : Data B)
variable {K : Type*} [Field K] [Algebra B K]

theorem isSquare_of_valuation
    (hK : ∀ k, IsSquare (algebraMap B K (D.d k)))
    (a : B) (ha : ∀ v : HeightOneSpectrum (𝓞 B), v ∉ S B → IsSquare (v.valuation B a)) :
    IsSquare (algebraMap B K a) := by
  by_cases h0 : a = 0
  · simp [h0]
  obtain ⟨T,b,hb⟩ := D.squareclasses (Units.mk0 a h0) ha
  change a * ∏ j ∈ T, D.d j = b * b at hb
  choose x hx using hK
  let y := ∏ j ∈ T, x j
  have hy : algebraMap B K (∏ j ∈ T, D.d j) = y * y := by
    simp only [map_prod,hx,Finset.prod_mul_distrib,y]
  have hne : y * y ≠ 0 := by
    rw [← hy]
    exact (map_ne_zero _).mpr (Finset.prod_ne_zero_iff.mpr fun j _ => D.radical_ne j)
  refine ⟨algebraMap B K b / y,?_⟩
  rw [div_mul_div_comm,eq_div_iff hne,← hy,← map_mul,← map_mul,hb]

theorem isSquare_of_dvd
    (hK : ∀ k, IsSquare (algebraMap B K (D.d k)))
    (a : 𝓞 B) (n : ℕ) (ha : a ∣ 30 ^ n) : IsSquare (algebraMap B K (a : B)) := by
  apply D.isSquare_of_valuation hK
  intro v hv
  have h1 : v.valuation B (a : B) = 1 := by
    rw [HeightOneSpectrum.valuation_of_algebraMap,HeightOneSpectrum.intValuation_eq_one_iff]
    intro h
    obtain ⟨y,hy⟩ := ha
    exact hv (v.isPrime.mem_of_pow_mem n (hy.symm ▸ v.asIdeal.mul_mem_right y h))
  rw [h1]
  exact IsSquare.one

theorem elementary_isSquare (k : Fin 11) :
    IsSquare (algebraMap B D.elementary (D.d k)) :=
  ⟨D.rootE k, by rw [← sq,D.rootE_sq]⟩

theorem elementary_isSquare_of_valuation
    (a : B) (ha : ∀ v : HeightOneSpectrum (𝓞 B), v ∉ S B → IsSquare (v.valuation B a)) :
    IsSquare (algebraMap B D.elementary a) :=
  D.isSquare_of_valuation D.elementary_isSquare a ha

theorem elementary_isSquare_neg_two : IsSquare (-2 : D.elementary) := by
  simpa [show ∀ x : 𝓞 B, (x : B) = algebraMap (𝓞 B) B x from fun _ => rfl,map_ofNat] using D.isSquare_of_dvd D.elementary_isSquare (-2) 1 ⟨-15,by norm_num⟩

theorem elementary_isSquare_three : IsSquare (3 : D.elementary) := by
  simpa [show ∀ x : 𝓞 B, (x : B) = algebraMap (𝓞 B) B x from fun _ => rfl,map_ofNat] using D.isSquare_of_dvd D.elementary_isSquare 3 1 ⟨10,by norm_num⟩

theorem elementary_isSquare_five : IsSquare (5 : D.elementary) := by
  simpa [show ∀ x : 𝓞 B, (x : B) = algebraMap (𝓞 B) B x from fun _ => rfl,map_ofNat] using D.isSquare_of_dvd D.elementary_isSquare 5 1 ⟨6,by norm_num⟩

theorem elementary_isSquare_neg_fifteen : IsSquare (-15 : D.elementary) := by
  simpa [show ∀ x : 𝓞 B, (x : B) = algebraMap (𝓞 B) B x from fun _ => rfl,map_ofNat] using D.isSquare_of_dvd D.elementary_isSquare (-15) 1 ⟨-2,by norm_num⟩

theorem isSquare_conjugate
    (hK : ∀ k, IsSquare (algebraMap B K (D.d k)))
    (σ : Gal(B/ℚ)) (k : Fin 11) : IsSquare (algebraMap B K (σ (D.d k))) := by
  have hd : onO σ (D.radical k) ∣ (30 : 𝓞 B)^36 := by
    simpa [map_ofNat] using map_dvd (onO σ) (D.radical_dvd k)
  simpa only [coe_onO,coe_radical,d] using D.isSquare_of_dvd hK _ 36 hd

omit [Algebra B K] in
theorem frame_conjugate (f : B →+* K) {i r u v : K} (h : Frame i r u v) :
    ∃ σ : Gal(B/ℚ), f (σ D.i) = i ∧ f (σ D.r) = r ∧ f (σ D.u) = u ∧ f (σ D.v) = v := by
  obtain ⟨⟨a,b,c⟩,hi,hr,hu⟩ := frame_signs (D.frame.map f) h
  let σ := D.aut (a,b,c)
  obtain ⟨hi',hr',hu'⟩ := D.aut_spec (a,b,c)
  have ei : f (σ D.i) = i := by unfold σ; rw [hi',hi]; cases a <;> simp [sgn]
  have er : f (σ D.r) = r := by unfold σ; rw [hr',hr]; cases b <;> simp [sgn]
  have eu : f (σ D.u) = u := by unfold σ; rw [hu',hu]; cases b <;> cases c <;> simp [sgn]
  refine ⟨σ,ei,er,eu,?_⟩
  have hu0 : u ≠ 0 := eu ▸ ((map_ne_zero f).mpr ((map_ne_zero σ).mpr D.u_ne))
  apply mul_left_cancel₀ hu0
  rw [← eu,← map_mul,← map_mul,D.uv]
  simp only [map_mul,map_ofNat,ei,er,eu,h.uv]

theorem isSquare_frame
    (hK : ∀ k, IsSquare (algebraMap B K (D.d k)))
    {i r u v : K} (h : Frame i r u v) (k : Fin 11) : IsSquare (rad k i r u v) := by
  obtain ⟨σ,hi,hr,hu,hv⟩ := D.frame_conjugate (algebraMap B K) h
  have e := D.isSquare_conjugate hK σ k
  change IsSquare (algebraMap B K (σ.toRingEquiv.toRingHom (rad k D.i D.r D.u D.v))) at e
  rw [map_rad,map_rad] at e
  rw [← hi,← hr,← hu,← hv]
  exact e

theorem elementary_isSquare_frame {i r u v : D.elementary}
    (h : Frame i r u v) (k : Fin 11) : IsSquare (rad k i r u v) :=
  D.isSquare_frame D.elementary_isSquare h k

end UnitDistance.MixedTower.Base.Data
