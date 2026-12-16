module

public import UnitDistance.BinaryTower.TowerExponent
public import UnitDistance.ConjugatePrimePairs

@[expose] public section

/-! Construct the full finite family of small split primes. The orbit
representatives omit the fixed points automatically. -/
namespace UnitDistance.BinaryTower.ProfileSix
open NumberField NumberFieldAnalysis RelativeIdealCosets Debit
open scoped Classical
set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2400000
noncomputable section

theorem pair_preimage {A : Type*} [Fintype A] (f : A → A)
    (hf : Function.Involutive f) {x : A} (hn : f x ≠ x) :
    ∃ p, FreeInvolution.pair f p = x := by
  have hne : (Fintype.equivFin A x).val ≠ (Fintype.equivFin A (f x)).val := by
    intro h
    exact hn ((Fintype.equivFin A).injective (Fin.ext h)).symm
  by_cases ht : (Fintype.equivFin A x).val < (Fintype.equivFin A (f x)).val
  · exact ⟨(⟨x,ht⟩,false),rfl⟩
  have ht' : (Fintype.equivFin A (f x)).val < (Fintype.equivFin A (f (f x))).val := by
    rw [hf]; omega
  exact ⟨(⟨f x,ht'⟩,true),hf x⟩

variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] [Algebra.IsQuadraticExtension F K]
  (ι : K ≃ₐ[F] K) (hι : ι ≠ 1)

include hι in
theorem singleton_of_fixed (P : Debit.Prime K)
    (hf : conjugateIdeal ι P.asIdeal = P.asIdeal) :
    Fintype.card (PrimeFiber F K (P.under (𝓞 F))) ≤ 1 := by
  let p := P.under (𝓞 F)
  have hm (Q : PrimeFiber F K p) : Q.val = P := by
    have := primeFiber_liesOver F K p (⟨P,rfl⟩ : PrimeFiber F K p)
    have := primeFiber_liesOver F K p Q
    have : p.asIdeal.IsMaximal := p.isPrime.isMaximal p.ne_bot
    have := P.isPrime
    have := Q.1.isPrime
    obtain ⟨g,hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup p.asIdeal P.asIdeal Q.1.asIdeal Gal(K/F)
    apply IsDedekindDomain.HeightOneSpectrum.ext
    rw [← hg]
    rcases UnitDistance.RelativeUnits.automorphism_eq_one_or ι hι g with rfl | rfl
    · rw [one_smul]
    · exact hf
  exact Fintype.card_le_one_iff.mpr (fun Q R => Subtype.ext ((hm Q).trans (hm R).symm))

def sizes := Finset.Icc 49 2890000
abbrev Label := ↥sizes
abbrev ListIndex := PrimePairIndex ι hι (fun q : Label => q.val)
def listFamily : PrimePairFamily ι (ListIndex ι hι) :=
  normPrimePairFamily ι hι _ Subtype.val_injective

theorem index_bounds (i : ListIndex ι hι) : 49 ≤ i.1.val ∧ i.1.val ≤ 2890000 :=
  Finset.mem_Icc.mp i.1.property

theorem list_norm (i : ListIndex ι hι) (b : Bool) :
    Debit.norm ((listFamily ι hι).prime (i,b)) = i.1.val :=
  normPrimePairFamily_norm ι hι _ Subtype.val_injective i b

theorem list_covers (hmin : ∀ P : Debit.Prime K, 49 ≤ Debit.norm P) :
    Covers K F (primes (listFamily ι hι)) := by
  intro P hq hc
  let a : Label := ⟨Debit.norm P,Finset.mem_Icc.mpr ⟨hmin P,hq⟩⟩
  let Q : PrimeNormFiber K a.val := ⟨P,rfl⟩
  have hn : conjugateNormFiber ι hι a.val Q ≠ Q := by
    intro he
    have hf : conjugateIdeal ι P.asIdeal = P.asIdeal :=
      congrArg (fun x : PrimeNormFiber K a.val => x.1.asIdeal) he
    have := singleton_of_fixed ι hι P hf
    omega
  obtain ⟨⟨x,b⟩,hx⟩ := pair_preimage _ (conjugateNormFiber_involutive ι hι a.val) hn
  exact Finset.mem_image.mpr ⟨(⟨a,x⟩,b),Finset.mem_univ _,congrArg Subtype.val hx⟩

end
end UnitDistance.BinaryTower.ProfileSix
