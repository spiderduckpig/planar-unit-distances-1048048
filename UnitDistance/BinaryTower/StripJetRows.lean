module

public import UnitDistance.BinaryTower.StripJetChart
public import UnitDistance.BinaryTower.DirectReprice
public import UnitDistance.BinaryTower.DirectJetRank

/-! At a translated label the Fox row is a left multiple of the row
at its residue representative. This also covers the labels outside
the initial list of discounted slots. -/

@[expose] public section

namespace UnitDistance.BinaryTower.DirectCode.Chart
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

open Slope Slope.Weights GroupAugmentation Presentation
open DirectGrowth (allRows)
open DirectGrowth.ExtendField (rows Vec)

variable {K G U : Type} [Field K] [Group G] [Ring U]
    {J : Finset ℕ} {W : ℕ → AddSubgroup U}
    {x : ℕ → U} {u : U} {L f : ℕ} {C : Cut}
    {b : ℕ → Vec K G}
    {D : Fox W (fun n => (rows K G (n+1)).toAddSubgroup) (A K G)}
    (p : Chart D (fun n => (power K G n).toAddSubgroup) x u L f)

include p

theorem label_step {j m : ℕ} (hl : Presentation.label C L j m)
    (hn : ∀ s, D.ev (atScale (shiftLetters x s) L j m) = 0) (s : ℕ) :
    D.d (atScale (shiftLetters x (s+f)) L j m) =
      D.ev u • D.d (atScale (shiftLetters x s) L j m) := by
  have he : u * atScale (shiftLetters x s) L j m =
      atScale (shiftLetters x (s+f)) L j m * u := by
    have hs : ∀ i, u * shiftLetters x s i = shiftLetters x (s+f) i * u := by
      intro i
      unfold shiftLetters
      rw [p.twist,Nat.add_assoc]
    exact (intertwines hs _).2 _
  have ha : atScale (shiftLetters x s) L j m ∈ W 1 :=
    p.weight.anti (le_trans (by decide : 1 ≤ 2) (at_least_two hl)) (scale_depth p.weight s hl)
  have hh := D.mul (atScale (shiftLetters x (s+f)) L j m) (u-1) p.unit
  rw [mul_sub,mul_one,map_sub,hn,zero_smul,sub_eq_zero] at hh
  rw [← hh,← he,D.mul _ _ ha]

theorem all_translates
    (hn : ∀ j m, Presentation.label C L j m → ∀ s, D.ev (atScale (shiftLetters x s) L j m) = 0)
    (hb : ∀ s < f, ∀ j m, Presentation.label C L j m →
      ∃ i ∈ J, b i = D.d (atScale (shiftLetters x s) L j m))
    (s j m : ℕ) (hl : Presentation.label C L j m) :
    D.d (atScale (shiftLetters x s) L j m) ∈ allRows b J := by
  have hf := p.dyad
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases h : s < f
    · obtain ⟨i,hi,he⟩ := hb s h j m hl
      exact Submodule.subset_span ⟨i,hi,1,by trivial,by rw [one_smul,he]⟩
    have hh := p.label_step hl (hn j m hl) (s-f)
    rw [Nat.sub_add_cancel (le_of_not_gt h)] at hh
    rw [hh]
    exact DirectGrowth.allRows_mul (ih (s-f) (by omega)) _

theorem jet_independent (data : DirectGrowth.Jet.Data (D.ev ∘ x) f)
    (three : DirectGrowth.Jet.Three (D.ev ∘ x) f)
    (four : DirectGrowth.Jet.Four (D.ev ∘ x) f) :
    ∀ i, available f i = true → ∀ l < f,
      DirectGrowth.BasisChange.Independent (localBasis D x L f i l) := by
  intro i _ l _
  exact data.seven (fun j => p.image.letters j) three four p.dyad p.large i l

end
end UnitDistance.BinaryTower.DirectCode.Chart
