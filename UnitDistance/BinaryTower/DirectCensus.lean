module

public import UnitDistance.BinaryTower.DirectList

@[expose] public section

/-! Select the exact number of marked places from lower bounds on the
norm-729 count. Additional places of this norm remain in the list. -/
namespace UnitDistance.BinaryTower.ProfileDirect
open NumberField NumberFieldAnalysis RelativeIdealCosets DirectDebit
open scoped Classical
set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2300000
noncomputable section

variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] [Algebra.IsQuadraticExtension F K]
  (ι : K ≃ₐ[F] K) (hι : ι ≠ 1)

theorem list_size :
    (Fintype.card (ListIndex ι hι) : ℝ) ≤ 100000000*(Module.finrank ℚ F : ℝ) := by
  have hd := Module.finrank_mul_finrank ℚ F K
  rw [Algebra.IsQuadraticExtension.finrank_eq_two F K] at hd
  have hp (q : Label) : Fintype.card (NormPairIndex ι hι q.val) ≤ Module.finrank ℚ K := by
    apply le_trans (Fintype.card_le_of_injective
      (fun i : NormPairIndex ι hι q.val => i.val) Subtype.val_injective)
    rw [← Nat.card_eq_fintype_card]
    exact primeNormCount_le_degree K (q := q.val) (by
      have hq : 3 ≤ q.val := (Finset.mem_Icc.mp q.property).1
      omega)
  have hc : Fintype.card Label ≤ 49000000 := by
    unfold Label
    rw [Fintype.card_coe]
    unfold sizes
    rw [Nat.card_Icc]
    omega
  suffices Fintype.card (ListIndex ι hι) ≤ 100000000*Module.finrank ℚ F by exact_mod_cast this
  unfold ListIndex PrimePairIndex
  rw [Fintype.card_sigma]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun q _ => hp q)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
  apply (Nat.mul_le_mul_right _ hc).trans
  omega

theorem enough (q n : ℕ) (hlo : 3 ≤ q) (hhi : q ≤ 49000000)
    (hc : n ≤ Fintype.card (NormPairIndex ι hι q)) :
    ∃ S : Finset (ListIndex ι hι), S.card = n ∧ ∀ i ∈ S, i.1.val = q := by
  let a : Label := ⟨q,Finset.mem_Icc.mpr ⟨hlo,hhi⟩⟩
  have he := Fintype.card_congr (primePairIndexFiberEquiv ι hι (fun q : Label => q.val) a)
  let T := Finset.univ.filter (fun i : ListIndex ι hι => i.1 = a)
  have ht : T.card = Fintype.card (NormPairIndex ι hι q) := by
    rw [Fintype.card_subtype] at he
    exact he
  obtain ⟨S,hs,hn⟩ := Finset.exists_subset_card_eq (hc.trans ht.ge)
  exact ⟨S,hn,fun i hi => congrArg Subtype.val (Finset.mem_filter.mp (hs hi)).2⟩

/-- A lower bound for the number of orbits of nonfixed primes. -/
theorem moved_count {q : ℕ} {I : Type*} [Fintype I] (P : I → DirectDebit.Prime K)
    (hi : Function.Injective P) (hq : ∀ i, DirectDebit.norm (P i) = q)
    (hm : ∀ i, conjugateIdeal ι (P i).asIdeal ≠ (P i).asIdeal) :
    Fintype.card I ≤ Fintype.card (NormPairIndex ι hι q) * 2 := by
  let p : I → PrimeNormFiber K q := fun i => ⟨P i,hq i⟩
  have h (i : I) : conjugateNormFiber ι hι q (p i) ≠ p i :=
    fun e => hm i (congrArg (fun x : PrimeNormFiber K q => x.1.asIdeal) e)
  choose f hf using fun i => ProfileSix.pair_preimage _ (conjugateNormFiber_involutive ι hι q) (h i)
  have hin : Function.Injective f := by
    intro i j he
    apply hi
    have hp : p i = p j := by rw [← hf i,← hf j,he]
    exact congrArg Subtype.val hp
  simpa only [Fintype.card_prod,Fintype.card_bool] using Fintype.card_le_of_injective f hin

structure Census (ι : K ≃ₐ[F] K) (hι : ι ≠ 1) : Prop where
  lower : ∀ P : DirectDebit.Prime K, 3 ≤ DirectDebit.norm P
  mark : ∃ n : ℕ, Module.finrank ℚ F = 18*n ∧ n ≤ Fintype.card (NormPairIndex ι hι 729)

theorem marked_list (hc : Census ι hι) :
    ∃ v : ListIndex ι hι → Place,
      (∀ i, (Ideal.absNorm ((listFamily ι hι).prime (i,false)).asIdeal : ℝ) =
        Witness.residueCard (v i)) ∧ Nonempty (Marks v (Module.finrank ℚ F)) := by
  obtain ⟨n,hd,h₇⟩ := hc.mark
  obtain ⟨A,hA,hq⟩ := enough ι hι 729 n (by decide) (by decide) h₇
  let v : ListIndex ι hι → Place := fun i =>
    ⟨i.1.val,if i ∈ A then 2 else if i.1.val ≤ 1690000 then 1 else 0,by have := (index_bounds ι hι i).1; omega⟩
  refine ⟨v,fun i => ?_,⟨⟨A,?_,?_,?_,list_size ι hι⟩⟩⟩
  · exact congrArg (fun z : ℕ => (z:ℝ)) (list_norm ι hι i false)
  · rw [hd,hA]; push_cast; ring
  · intro i hi
    simp [v,hi,hq i hi,mainMark]
  · intro i hi
    obtain ⟨hl,hu⟩ := index_bounds ι hι i
    by_cases hs : i.1.val ≤ 1690000
    · exact Or.inl ⟨by simp [v,hi,hs],by change (3:ℝ) ≤ (i.1.val:ℝ); exact_mod_cast hl,
        by change (i.1.val:ℝ) ≤ 1690000; exact_mod_cast hs⟩
    · exact Or.inr ⟨by simp [v,hi,hs],
        by change (1690000:ℝ) < (i.1.val:ℝ); exact_mod_cast lt_of_not_ge hs,
        by change (i.1.val:ℝ) ≤ 49000000; exact_mod_cast hu⟩

end
end UnitDistance.BinaryTower.ProfileDirect
