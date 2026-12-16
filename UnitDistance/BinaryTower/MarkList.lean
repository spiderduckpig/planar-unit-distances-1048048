module

public import UnitDistance.BinaryTower.PrimeList

@[expose] public section

/-! Select the exact number of marked places from lower bounds on the
two prime counts. Additional places of either norm remain in the list. -/
namespace UnitDistance.BinaryTower.ProfileSix
open NumberField NumberFieldAnalysis RelativeIdealCosets Debit
open scoped Classical
set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2300000
noncomputable section

variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] [Algebra.IsQuadraticExtension F K]
  (ι : K ≃ₐ[F] K) (hι : ι ≠ 1)

def FreeAt (q : ℕ) : Prop :=
  ∀ P : PrimeNormFiber K q, conjugateIdeal ι P.1.asIdeal ≠ P.1.asIdeal

theorem enough (q n : ℕ) (hlo : 49 ≤ q) (hhi : q ≤ 2890000)
    (hfree : FreeAt ι q) (hc : n*2 ≤ primeNormCount K q) :
    ∃ S : Finset (ListIndex ι hι), S.card = n ∧ ∀ i ∈ S, i.1.val = q := by
  let a : Label := ⟨q,Finset.mem_Icc.mpr ⟨hlo,hhi⟩⟩
  have he := primePairIndexFiber_card_mul_two ι hι (fun q : Label => q.val) a hfree
  let T := Finset.univ.filter (fun i : ListIndex ι hι => i.1 = a)
  have ht : T.card*2 = primeNormCount K q := by
    rw [Fintype.card_subtype] at he
    exact he
  obtain ⟨S,hs,hn⟩ := Finset.exists_subset_card_eq (by omega : n ≤ T.card)
  exact ⟨S,hn,fun i hi => congrArg Subtype.val (Finset.mem_filter.mp (hs hi)).2⟩

structure Census (ι : K ≃ₐ[F] K) : Prop where
  lower : ∀ P : Debit.Prime K, 49 ≤ Debit.norm P
  seven : FreeAt ι 2401
  eleven : FreeAt ι 14641
  counts : ∃ n : ℕ, Module.finrank ℚ F = 24*n ∧
    4*n ≤ primeNormCount K 2401 ∧ 2*n ≤ primeNormCount K 14641

theorem marked_list (hc : Census ι) :
    ∃ v : ListIndex ι hι → Place,
      (∀ i, (Ideal.absNorm ((listFamily ι hι).prime (i,false)).asIdeal : ℝ) =
        Witness.residueCard (v i)) ∧ Nonempty (Marks v (Module.finrank ℚ F)) := by
  obtain ⟨n,hd,h₇,h₁₁⟩ := hc.counts
  obtain ⟨A,hA,hq⟩ := enough ι hι 2401 (2*n) (by decide) (by decide) hc.seven (by omega)
  obtain ⟨B,hB,hr⟩ := enough ι hι 14641 n (by decide) (by decide) hc.eleven (by omega)
  have hdj : Disjoint A B := Finset.disjoint_left.mpr (fun {i} hi hj => by
    have := hq i hi
    have := hr i hj
    omega)
  let v : ListIndex ι hι → Place := fun i =>
    ⟨i.1.val,if i ∈ A then 2 else 1,by have := (index_bounds ι hι i).1; omega⟩
  refine ⟨v,fun i => ?_,⟨⟨A,B,hdj,?_,?_,?_,?_,?_⟩⟩⟩
  · exact congrArg (fun z : ℕ => (z:ℝ)) (list_norm ι hι i false)
  · rw [hd,hA]; push_cast; ring
  · rw [hd,hB]; push_cast; ring
  · intro i hi
    simp [v,hi,hq i hi,seven]
  · intro i hi
    have hn : i ∉ A := fun he => Finset.disjoint_left.mp hdj he hi
    simp [v,hn,hr i hi,eleven]
  · intro i hi _
    obtain ⟨hl,hu⟩ := index_bounds ι hι i
    exact ⟨ite_eq_right hi,by change (49:ℝ) ≤ (i.1.val:ℝ); exact_mod_cast hl,
      by change (i.1.val:ℝ) ≤ 2890000; exact_mod_cast hu⟩

end
end UnitDistance.BinaryTower.ProfileSix
