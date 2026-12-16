module

public import UnitDistance.BinaryTower.DirectTraceData

@[expose] public section

/-! Two distinct conjugate primes of norm 27 with explicit generators. -/
namespace UnitDistance.BinaryTower.Direct
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open NumberField Polynomial
noncomputable section

open Descent

theorem large_ideal {I : Ideal (𝓞 B)} (hp : 0 < I.absNorm) (h : I ≠ ⊤) :
    11 ≤ I.absNorm := by
  rw [← nrm_abs] at hp ⊢
  exact nonunit hp (fun he => h (top_of_norm (Ideal.isUnit_iff.mpr he)))

theorem small_prime {I : Ideal (𝓞 B)} (hn : I.absNorm = 27) : I.IsMaximal := by
  obtain ⟨P,hP,hIP⟩ := Ideal.exists_le_maximal I (by
    intro he
    rw [he,Ideal.absNorm_top] at hn
    contradiction)
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr hIP
  rw [hJ,map_mul] at hn
  have hp : 0 < P.absNorm := Nat.pos_of_ne_zero (fun h => by rw [h,zero_mul] at hn; omega)
  have hj : 0 < J.absNorm := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at hn; omega)
  have h' : J = ⊤ := by
    by_contra h
    exact indivisible (.inl (by decide : 27 ≤ 32)) (large_ideal hp hP.ne_top) (large_ideal hj h) hn.symm
  rwa [hJ,h',Ideal.mul_top]

def z : 𝓞 B := integralEta+i (markShift.ev root)

theorem z_norm : RingOfIntegers.norm A z = markNorm.ev root := by
  apply IsFractionRing.injective (𝓞 A) A
  change Algebra.norm A (algebraMap (𝓞 B) B z) = _
  rw [z,map_add,i,← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply (𝓞 A) A B,← mark_eq,
    V.ev_add,V.ev_add,V.ev_mul eq_root,
    map_add (algebraMap (𝓞 A) A),map_add (algebraMap (𝓞 A) A),map_mul,
    V.map_ev _ (algebraMap (𝓞 A) A),V.map_ev m (algebraMap (𝓞 A) A)]
  exact (norm_shift (markShift.ev theta)).trans (by rw [sq]; rfl)

def leftPrime := Ideal.span ({z} : Set (𝓞 B))
def rightPrime := Ideal.span ({c z} : Set (𝓞 B))

theorem exchanged : leftPrime.map c = rightPrime := by
  rw [leftPrime,rightPrime,Ideal.map_span,Set.image_singleton]

theorem norm_left : leftPrime.absNorm = 27 := by
  rw [← nrm_abs,leftPrime,nrm_span,z_norm,Ideal.absNorm_span_singleton,norm_markNorm]
  rfl

theorem norm_right : rightPrime.absNorm = 27 := by
  rw [← exchanged,← nrm_abs,nrm,Ideal.relNorm_map_algEquiv]
  exact (nrm_abs leftPrime).trans norm_left

instance max_left : leftPrime.IsMaximal := small_prime norm_left
instance max_right : rightPrime.IsMaximal := small_prime norm_right

theorem separate : leftPrime ≠ rightPrime := by
  intro h
  have hz : z ∈ leftPrime := Ideal.mem_span_singleton_self _
  have hc : c z ∈ leftPrime := h.symm ▸ (show c z ∈ rightPrime from Ideal.mem_span_singleton_self _)
  have he : z-c z = r := by
    rw [z,map_add,c_eta,r,c.commutes]
    ring
  have hr := leftPrime.sub_mem hz hc
  rw [he] at hr
  have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hr)
  rw [norm_left,← nrm_abs (Ideal.span {r}),rad_norm,size_delta] at hd
  exact (by decide : ¬ 27 ∣ 343) hd

theorem minus_square_test {F : Type*} [Field F] [Fintype F] (hc : Fintype.card F = 27)
    (hne : (2:F) ≠ 0) : ¬ IsSquare (-1:F) := by
  rintro ⟨x,hx⟩
  have h0 : x ≠ 0 := by rintro rfl; simp at hx
  have ht := FiniteField.pow_card_sub_one_eq_one x h0
  rw [hc,show 27-1 = 2*13 from rfl,pow_mul,sq,← hx] at ht
  norm_num at ht
  apply hne
  linear_combination -ht

theorem mark_obstruction (P : Ideal (𝓞 B)) [P.IsMaximal] (hp : P.absNorm = 27) :
    ¬ IsSquare (-1 : 𝓞 B ⧸ P) := by
  let F := 𝓞 B ⧸ P
  let _ : Field F := Ideal.Quotient.field P
  let _ : Finite F := (Ideal.absNorm_ne_zero_iff P).mp (by rw [hp]; decide)
  let _ : Fintype F := Fintype.ofFinite F
  apply minus_square_test
  · rw [Fintype.card_eq_nat_card,← hp,Ideal.absNorm_apply,Submodule.cardQuot_apply]
  intro h
  have he : Ideal.Quotient.mk P 2 = 0 := (map_ofNat _ 2).trans h
  have h' := Ideal.absNorm_dvd_absNorm_of_le
    ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.Quotient.eq_zero_iff_mem.mp he))
  change _ ∣ Ideal.absNorm (Ideal.span {((2:ℕ) : 𝓞 B)}) at h'
  rw [hp,Ideal.absNorm_span_natCast,← IsFractionRing.finrank_eq ℤ ℚ (𝓞 B) B,degree_B] at h'
  exact (by decide : ¬ (27:ℕ) ∣ 2^18) h'

end

end UnitDistance.BinaryTower.Direct
