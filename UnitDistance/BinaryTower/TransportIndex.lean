module

public import UnitDistance.BinaryTower.TransportScale
public import UnitDistance.BinaryTower.DirectSlots

@[expose] public section

/-! Finite indexing of all scaled labels. Summability gives a
uniform height cutoff, even over an infinite field. The columns
of the discounted rows are kept in their designated slots. -/
namespace UnitDistance.BinaryTower.Ramification.Compare.Transport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000
noncomputable section


open DirectGrowth
open DirectCode (available allowed column)
open DirectCode.Wide (datum)
open Presentation (label weight)
open scoped Classical
open Filter Finset

namespace Index

variable {C : Cut} {L j m f : ℕ}

theorem height_bound (C : Cut) (L : ℕ) : ∃ N, ∀ j m, label C L j m → j < N := by
  have ht := (C.all_terms (t:=1/2) (by norm_num) (by norm_num)).summable.tendsto_atTop_zero
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (ht.eventually (gt_mem_nhds (by positivity : (0:ℝ) < (1/2:ℝ)^L)))
  refine ⟨N+1,fun j m hl => ?_⟩
  rcases hl with ⟨rfl,_⟩ | ⟨hj,hm,h₁,h₂,hw⟩
  · omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  by_contra! hh
  have he := hN j (by omega)
  have ha := ((C.admissible _ _).mp ⟨hm,h₁,h₂⟩).1
  change (C.weight (1/2) j : ℝ) < (1/2:ℝ)^L at he
  simp only [Cut.weight,← ha,h₂,↓reduceIte] at he
  push_cast at he
  exact (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hw).not_gt he

theorem argument (h : label C L j m) : m = if j=0 then 2 else C.first (2^j) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨hj,hm,h₁,h₂,_⟩
  · rfl
  rw [ite_eq_right hj.ne']
  exact ((C.admissible _ _).mp ⟨hm,h₁,h₂⟩).1

theorem accepted (h : label C L j m) : C.Accept j (weight j m) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨hp,hm,h₁,h₂,_⟩
  · exact .inl ⟨rfl,rfl⟩
  exact .inr ⟨m,hp,hm,h₁,h₂,by rw [weight,ite_eq_right hp.ne']⟩

def tag (f j : ℕ) :=
  if h : ∃ i, available f i = true ∧ (datum i).1 = j then column h.choose else 12+j

theorem coherent (hf : f = 8 ∨ f = 10) {a b : ℕ}
    (ha : available f a = true) (hb : available f b = true) :
    (datum a).1 = (datum b).1 ↔ column a = column b := by
  have he : ∀ i j : Fin 15, available f i = true → available f j = true →
      ((datum i).1 = (datum j).1 ↔ column i = column j) := by
    rcases hf with rfl|rfl <;> decide +kernel
  exact he ⟨a,allowed ha⟩ ⟨b,allowed hb⟩ ha hb

theorem low (hf : f = 8 ∨ f = 10) {i : ℕ} (hi : available f i = true) :
    tag f (datum i).1 = column i := by
  have h : ∃ a, available f a = true ∧ (datum a).1 = (datum i).1 := ⟨i,hi,rfl⟩
  rw [tag,dite_eq_left h]
  exact (coherent hf h.choose_spec.1 hi).mp h.choose_spec.2

theorem tag_injective (hf : f = 8 ∨ f = 10) : Function.Injective (tag f) := by
  have h : ∀ i, available f i = true → column i < 12 := by
    intro i hi
    have := allowed hi
    unfold column
    exact lt_of_le_of_lt (min_le_right _ _) (by omega)
  intro a b
  unfold tag
  split_ifs with ha hb hb
  · intro he
    exact ha.choose_spec.2.symm.trans
      (((coherent hf ha.choose_spec.1 hb.choose_spec.1).mpr he).trans hb.choose_spec.2)
  · have := h _ ha.choose_spec.1
    omega
  · have := h _ hb.choose_spec.1
    omega
  omega

theorem listed (hc : DirectGrowth.labels C f = true) (hl : 10 ≤ L) {i : ℕ} (hi : available f i = true) :
    label C L (datum i).1 (datum i).2 ∧ weight (datum i).1 (datum i).2 = DirectCode.degree i := by
  have hh := List.all_eq_true.mp hc i (List.mem_range.mpr (allowed hi))
  simp only [hi,Bool.not_true,Bool.false_or,decide_eq_true_eq] at hh
  refine ⟨?_,?_⟩
  · rcases hh with hh | ⟨hj,hm,h₁,h₂,hw⟩
    · exact .inl hh
    exact .inr ⟨hj,hm,h₁,h₂,hw.trans hl⟩
  have he : ∀ i : Fin 15, weight (datum i).1 (datum i).2 = DirectCode.degree i := by
    decide +kernel
  exact he ⟨i,allowed hi⟩

def number (f : ℕ) (z : Fin f × ℕ) : ℕ := tag f z.2 * f + z.1.val

theorem number_injective (hf : f = 8 ∨ f = 10) : Function.Injective (number f) := by
  rintro ⟨s,j⟩ ⟨t,m⟩ he
  change tag f j * f + s.val = tag f m * f + t.val at he
  have hh : tag f j = tag f m ∧ s.val = t.val := by
    rcases hf with rfl|rfl <;> omega
  exact Prod.ext (Fin.ext hh.2) (tag_injective hf hh.1)

theorem allocate (C : Cut) (L : ℕ) (hf : f = 8 ∨ f = 10) :
    ∃ (ι : ℕ → Fin f × ℕ) (J : Finset ℕ),
      Set.InjOn ι J ∧
      (∀ l ∈ J, ∃ m, label C L (ι l).2 m) ∧
      ∀ z : Fin f × ℕ, ∀ m, label C L z.2 m → number f z ∈ J ∧ ι (number f z) = z := by
  let : Nonempty (Fin f × ℕ) := ⟨⟨0,by omega⟩,0⟩
  let ι := Function.invFun (number f)
  have hi : Function.LeftInverse ι (number f) := Function.leftInverse_invFun (number_injective hf)
  obtain ⟨N,hN⟩ := height_bound C L
  let K := ((univ : Finset (Fin f)) ×ˢ range N).filter (fun z => ∃ m, label C L z.2 m)
  refine ⟨ι,K.image (number f),?_,?_,?_⟩
  · intro a ha b hb he
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    obtain ⟨y,_,rfl⟩ := mem_image.mp hb
    rw [hi x,hi y] at he
    exact congrArg _ he
  · intro l hl
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hl
    rw [hi z]
    exact (mem_filter.mp hz).2
  intro z m hm
  exact ⟨mem_image_of_mem _ (mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_univ _,mem_range.mpr (hN _ _ hm)⟩,m,hm⟩),hi z⟩

end Index


end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
