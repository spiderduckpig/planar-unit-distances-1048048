module

public import UnitDistance.BinaryTower.DirectWildDifferent
public import UnitDistance.BinaryTower.DirectDyads
public import UnitDistance.BinaryTower.DirectMarks
public import UnitDistance.BinaryTower.DirectInertia

@[expose] public section

/-! The actual base, its marks, the two distinguished primes over 2 and their conjugation action. -/
namespace UnitDistance.BinaryTower.ProfileDirect
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open NumberField NumberFieldAnalysis RelativeIdealCosets
open scoped Classical
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Direct
open Direct.Descent (c invol)
open ProfileSix (Doubled NegatesI)

def left : Debit.Prime B :=
  ⟨leftPrime,max_left.isPrime,Ideal.absNorm_eq_zero_iff.not.mp (by rw [norm_left]; decide)⟩

def right : Debit.Prime B :=
  ⟨rightPrime,max_right.isPrime,Ideal.absNorm_eq_zero_iff.not.mp (by rw [norm_right]; decide)⟩

def marks : Fin 2 → Debit.Prime B := ![left,right]

theorem norm_marks (i : Fin 2) : Debit.norm (marks i) = 27 := by
  fin_cases i
  · exact norm_left
  · exact norm_right

theorem marks_inj : Function.Injective marks := by
  intro i j h
  have he := congrArg (fun v : Debit.Prime B => v.asIdeal) h
  fin_cases i <;> fin_cases j
  · rfl
  · exact (separate he).elim
  · exact (separate he.symm).elim
  · rfl

def dyads : Fin 2 → Debit.Prime B :=
  ![⟨D4,prime4.isPrime,Ideal.absNorm_eq_zero_iff.not.mp (by rw [norm_D4]; decide)⟩,
    ⟨D5,prime5.isPrime,Ideal.absNorm_eq_zero_iff.not.mp (by rw [norm_D5]; decide)⟩]

theorem norm_dyads (i : Fin 2) : Debit.norm (dyads i) = Ramification.norms i := by
  fin_cases i
  · exact norm_D4
  · exact norm_D5

theorem base_lower (P : Debit.Prime B) : 3 ≤ Debit.norm P := by
  exact le_trans (by decide : 3 ≤ 11) (large_ideal
    (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr P.ne_bot)) P.isPrime.ne_top)

theorem mark_not_stable (i : Fin 2) (h : ∀ x ∈ (marks i).asIdeal, c x ∈ (marks i).asIdeal) :
    False := by
  have hx : z ∈ leftPrime := Ideal.mem_span_singleton_self _
  have hy : c z ∈ rightPrime := Ideal.mem_span_singleton_self _
  have hb : z ∈ (marks i).asIdeal ∧ c z ∈ (marks i).asIdeal := by
    fin_cases i
    · exact ⟨hx,h _ hx⟩
    · have hz := h _ hy
      rw [invol] at hz
      exact ⟨hz,hy⟩
  have he : z-c z = Descent.r := by
    rw [z,map_add,Descent.c_eta,Descent.r,c.commutes]
    ring
  have hr := (marks i).asIdeal.sub_mem hb.1 hb.2
  rw [he] at hr
  have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hr)
  have hm : (marks i).asIdeal.absNorm = 27 := norm_marks i
  rw [hm,← Descent.nrm_abs (Ideal.span {Descent.r}),Descent.rad_norm,size_delta] at hd
  exact (by decide : ¬ 27 ∣ 343) hd

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K] [Algebra.IsQuadraticExtension F K] [Algebra B K]
  (ι : K ≃ₐ[F] K)

def Extends : Prop :=
  ∀ x : 𝓞 B, ι • (algebraMap (𝓞 B) (𝓞 K) x) = algebraMap (𝓞 B) (𝓞 K) (c x)

theorem no_inertia (hι : ι ≠ 1) (hi : NegatesI ι) (he : Extends ι) :
    FiniteUnramified F K := by
  apply unramified ι hι hi (algebraMap (𝓞 B) (𝓞 K) integralEta)
  rw [he,Descent.c_eta,map_sub,map_one]

theorem moved (he : Extends ι) (i : Fin 2) (P : PrimeFiber B K (marks i)) :
    conjugateIdeal ι P.1.asIdeal ≠ P.1.asIdeal := by
  intro h
  apply mark_not_stable i
  intro x hx
  rw [← P.2] at hx ⊢
  change algebraMap (𝓞 B) (𝓞 K) x ∈ P.1.asIdeal at hx
  change algebraMap (𝓞 B) (𝓞 K) (c x) ∈ P.1.asIdeal
  rw [← he,← h]
  exact Ideal.mem_map_of_mem (RingOfIntegers.mapRingHom ι.toRingHom) hx

end

end UnitDistance.BinaryTower.ProfileDirect
