module

public import UnitDistance.Octic.Group.Obstruction

@[expose] public section
set_option autoImplicit false

/-! Elementary factors for full tame blocks and single square relations. -/
noncomputable section
namespace UnitDistance.Octic.Elementary

open GroupAugmentation

abbrev F := ZMod 2
abbrev D (d : ℕ) := Multiplicative (Fin d → F)

def gen (d : ℕ) (i : Fin d) : D d := Multiplicative.ofAdd (Pi.single i 1)

theorem gen_top (d : ℕ) : Subgroup.closure (Set.range (gen d)) = ⊤ := by
  apply top_unique
  intro v _
  have hv : v = ∏ i : Fin d, Multiplicative.ofAdd (Pi.single i (v.toAdd i)) := by
    rw [← ofAdd_sum, Finset.univ_sum_single]
    rfl
  rw [hv]
  apply Subgroup.prod_mem
  intro i _
  have h : ∀ a : F, a = 0 ∨ a = 1 := by decide +kernel
  rcases h (v.toAdd i) with hi | hi
  · rw [hi, Pi.single_zero]
    exact Subgroup.one_mem _
  · rw [hi]
    exact Subgroup.subset_closure ⟨i,rfl⟩

theorem card (d : ℕ) : Nat.card (D d) = 2^d := by
  change Nat.card (Fin d → ZMod 2) = _
  rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]

theorem isTwo (d : ℕ) : IsPGroup 2 (D d) := IsPGroup.of_card (card d)

variable {d : ℕ} {P : Type} [Group P]

/-- Detecting the local elementary quotient in degree one suffices. -/
def directions (f : D d →* P)
    (h : ∀ x, f x ∈ dimensionSubgroup F P 2 → x = 1) :
    Fox.Directions f (fun _ : Fin d => 1) where
  g := gen d
  card := (card d).symm
  positive _ := by decide
  mem _ := by simp
  detect n hn x hx := by
    by_cases h1 : n = 1
    · have hm : x ∈ Subgroup.closure (Set.range (gen d)) := by rw [gen_top]; trivial
      refine Subgroup.closure_mono ?_ hm
      rintro _ ⟨i,rfl⟩
      exact ⟨i,h1.le,rfl⟩
    rw [h x (dimensionSubgroup_antitone F P (by omega : 2 ≤ n) hx)]
    exact Subgroup.one_mem _

end UnitDistance.Octic.Elementary
