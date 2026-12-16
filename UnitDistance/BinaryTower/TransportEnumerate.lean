module

public import UnitDistance.BinaryTower.TransportIndex

@[expose] public section

/-! Simultaneously list every equation and preserve the
discounted slots of the rank test. No cutoff on group size or
additional condition on the chosen chart is needed. -/
namespace UnitDistance.BinaryTower.Ramification.Compare.Transport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section


open GroupAugmentation Finset DirectGrowth DirectGrowth.ExtendField
open scoped Classical

variable {U M : Type} [Group U] [Field M]

open Slope Slope.Weights
open DirectCode (available Fox Chart)
open DirectCode.Wide (datum)
open Presentation (label weight scale_depth at_least_two)

variable {R : Type} [Ring R] {W : ℕ → AddSubgroup R} {x : ℕ → R} {u : R}
    {D : Fox W (fun n => (rows M U (n+1)).toAddSubgroup) (A M U)}
    {C : Cut} {L f : ℕ}

theorem enumerate_rows (p : Chart D (fun n => (power M U n).toAddSubgroup) x u L f)
    (hc : DirectGrowth.labels C f = true) :
    ∃ (b : ℕ → Vec M U) (J : Finset ℕ) (a : ℕ → ℕ) (ι : ℕ → Fin f × ℕ),
      (∀ i, available f i = true → ∀ l < f, slot f i l ∈ J ∧
        a (slot f i l) = DirectCode.degree i ∧ b (slot f i l) = baseRow D x L i l) ∧
      (∀ j ∈ J, b j ∈ rows M U (a j)) ∧ Set.InjOn ι J ∧
      (∀ i ∈ J, C.Accept (ι i).2 (a i)) ∧
      (∀ l ∈ J, ∃ s j m, label C L j m ∧ b l = D.d (atScale (shiftLetters x s) L j m)) ∧
      (∀ s < f, ∀ j m, label C L j m →
        ∃ l ∈ J, b l = D.d (atScale (shiftLetters x s) L j m)) := by
  obtain ⟨ι,J,hi,hj,ht⟩ := Index.allocate C L p.dyad
  let m (l : ℕ) := if (ι l).2 = 0 then 2 else C.first (2^(ι l).2)
  let a (l : ℕ) := weight (ι l).2 (m l)
  let b (l : ℕ) := D.d (atScale (shiftLetters x (ι l).1) L (ι l).2 (m l))
  have hl (l : ℕ) (h : l ∈ J) : label C L (ι l).2 (m l) := by
    obtain ⟨n,hn⟩ := hj l h
    exact (show n = m l from Index.argument hn) ▸ hn
  have get (s j n : ℕ) (hs : s < f) (hn : label C L j n) :
      let l := Index.tag f j * f + s
      l ∈ J ∧ a l = weight j n ∧ b l = D.d (atScale (shiftLetters x s) L j n) := by
    obtain ⟨h₁,h₂⟩ := ht (⟨s,hs⟩,j) n hn
    change ι (Index.tag f j * f + s) = (⟨s,hs⟩,j) at h₂
    refine ⟨h₁,?_⟩
    simp [a,b,m,h₂,← Index.argument hn]
  refine ⟨b,J,a,ι,?_,?_,hi,fun l h => Index.accepted (hl l h),
    fun l h => ⟨_,_,_,hl l h,rfl⟩,?_⟩
  · intro i he l hlt
    obtain ⟨hh,hw⟩ := Index.listed hc p.large he
    have hv := get l _ _ hlt hh
    rw [Index.low p.dyad he,hw] at hv
    exact hv
  · intro l h
    have hm := scale_depth p.weight (ι l).1 (hl l h)
    have h₂ := at_least_two (hl l h)
    have he : a l - 1 + 1 = a l := by unfold a; omega
    have hd : b l ∈ rows M U (a l - 1 + 1) :=
      D.order (a l - 1) _ (p.weight.anti he.le hm)
    rwa [he] at hd
  intro s hs j n hn
  have hv := get s j n hs hn
  exact ⟨_,hv.1,hv.2.2⟩


end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
