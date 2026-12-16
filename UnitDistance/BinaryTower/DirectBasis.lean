module

public import UnitDistance.BinaryTower.DirectUnits

@[expose] public section

/-! The five proposed units account for all square classes in the degree-nine subfield. -/
namespace UnitDistance.BinaryTower.Direct
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open NumberField Polynomial
noncomputable section

namespace Square

variable {ι : Type} [DecidableEq ι]
variable {K : Type} [Field K]

def word (u : ι → (𝓞 K)ˣ) (s : Finset ι) := ∏ i ∈ s, project K (u i)

omit [DecidableEq ι] in
theorem word_eq (u : ι → (𝓞 K)ˣ) (s : Finset ι) :
    word u s = project K (∏ i ∈ s, u i) := (map_prod _ _ _).symm

theorem word_injective (u : ι → (𝓞 K)ˣ)
    (hind : ∀ s : Finset ι, s.Nonempty → ¬ IsSquare (∏ i ∈ s, u i)) :
    Function.Injective (word u) := by
  intro T U h
  by_contra he
  have hn : ((T \ U) ∪ (U \ T)).Nonempty := by
    by_contra! h'
    apply he
    ext i
    have := Finset.notMem_empty i
    rw [← h',Finset.mem_union,Finset.mem_sdiff,Finset.mem_sdiff] at this
    tauto
  have hd : Disjoint (T \ U) (U \ T) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  apply hind _ hn
  apply square
  rw [← word_eq,word,Finset.prod_union hd]
  have hs : word u (T \ U) = word u (U \ T) :=
    (Finset.prod_sdiff_eq_prod_sdiff_iff (f:=fun i => project K (u i)) (s:=T) (t:=U)).mpr h
  change word u (T \ U) * word u (U \ T) = 1
  rw [hs,word_eq,sq_project]

theorem bijective_of_bound {I L : Type} [Finite I] [Finite L] {f : I → L}
    (hin : Function.Injective f) (h : Nat.card L ≤ Nat.card I) : Function.Bijective f :=
  (Nat.bijective_iff_injective_and_card _).mpr ⟨hin,
    le_antisymm (Nat.card_le_card_of_injective f hin) h⟩

theorem basisA : Function.Bijective (word unitA) := by
  apply bijective_of_bound (word_injective unitA (fun _ hs => independent hs))
  rw [Nat.card_eq_fintype_card (α:=Finset (Fin 5)),Fintype.card_finset,Fintype.card_fin]
  exact upper_A

theorem repA (u : (𝓞 A)ˣ) : ∃ s : Finset (Fin 5), ∃ z : (𝓞 A)ˣ,
    u = z^2 * ∏ i ∈ s, unitA i := by
  obtain ⟨s,hs⟩ := basisA.surjective (project A u)
  rw [word_eq] at hs
  have hh : project A (u / ∏ i ∈ s, unitA i) = 1 := by rw [_root_.map_div,hs,div_self']
  obtain ⟨z,hz⟩ := square A hh
  exact ⟨s,z,(div_eq_iff_eq_mul.mp (hz.trans (sq z).symm))⟩

end Square

end

end UnitDistance.BinaryTower.Direct
