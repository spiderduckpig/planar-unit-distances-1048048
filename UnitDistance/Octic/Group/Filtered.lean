module

public import UnitDistance.FilteredOptimizedGolodShafarevich
public import UnitDistance.GroupAugmentationRelationBlocks
public import UnitDistance.JenningsBinaryHilbert

@[expose] public section
set_option autoImplicit false

/-!
# Filtered Fox obstruction without a distinguished local factor

In the octic presentation one tame native relation is omitted. The two
remaining squares there are treated as separate cyclic factors. All blocks
can therefore be estimated by the same filtered induction theorem. We use
actual group homomorphisms and actual completed presentations.
-/

noncomputable section

namespace UnitDistance.Octic.Fox

open GroupAugmentation FilteredHilbert

local notation "F" => ZMod 2

variable {D P : Type} [Group D] [Group P]

/-- A list of local directions detected at their assigned degrees in P.
For the last condition one can test the image in any further quotient of P. -/
structure Directions {r : ℕ} (f : D →* P) (w : Fin r → ℕ) where
  g : Fin r → D
  card : 2^r = Nat.card D
  positive : ∀ i, 1 ≤ w i
  mem : ∀ i, g i ∈ dimensionSubgroup F D (w i)
  detect : ∀ n, 1 ≤ n → ∀ x, f x ∈ dimensionSubgroup F P n →
    x ∈ Subgroup.closure {x | ∃ i, n ≤ w i ∧ x = g i}

namespace Directions
variable {r : ℕ} {f : D →* P} {w : Fin r → ℕ} (B : Directions f w)

include B in
theorem reflect (n : ℕ) (hn : 1 ≤ n) (x : D)
    (hx : f x ∈ dimensionSubgroup F P n) : x ∈ dimensionSubgroup F D n := by
  suffices h : Subgroup.closure {x | ∃ i, n ≤ w i ∧ x = B.g i} ≤ dimensionSubgroup F D n from
    h (B.detect n hn x hx)
  refine (Subgroup.closure_le _).mpr ?_
  rintro _ ⟨i, hi, rfl⟩
  exact dimensionSubgroup_antitone F D hi (B.mem i)

include B in
theorem layers (n : ℕ) : Function.Injective (layerMap F D f n) :=
  (layerMap_injective_iff F D f n).mpr fun x _ hx => B.reflect (n+1) (by omega) x hx

include B in
theorem hilbert [Finite D] (hD : IsPGroup 2 D) :
    hilbertPolynomial D = ∏ i, (1 + Polynomial.X^(w i)) := by
  apply hilbertPolynomial_of_homogeneous_generators D hD r B.g w B.positive B.mem _ B.card
  intro n hn x hx
  exact B.detect n hn x (map_dimensionSubgroup_le F D f n ⟨x,hx,rfl⟩)

end Directions

variable {J ι : Type} [Fintype J] [Fintype ι] (κ : J → Type)
    [∀ j, Fintype (κ j)] [Finite P]

/-- The completed presentation of a finite 2-group with strictly embedded
local groups has positive local-block coefficient throughout [0,1]. -/
theorem positive (generators : ι → P) (hP : IsPGroup 2 P)
    (hgen : Subgroup.closure (Set.range generators) = ⊤)
    (G : J → Type) [∀ j, Group (G j)] [∀ j, Finite (G j)]
    (localGen : ∀ j, κ j → G j) (f : ∀ j, G j →* P)
    (words : ∀ j, κ j → FreeGroup ι)
    (hG : ∀ j, IsPGroup 2 (G j))
    (hlg : ∀ j, Subgroup.closure (Set.range (localGen j)) = ⊤)
    (hwords : ∀ j i, FreeGroup.lift generators (words j i) = f j (localGen j i))
    (hlayers : ∀ j n, Function.Injective (layerMap F (G j) (f j) n))
    (relations : Set (CompletedWords ι))
    (hpresentation : CompletedProTwoPresentation P generators relations)
    (hcover : CompletedFoxRowCoverage P generators κ words relations)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < 1 - (Fintype.card ι : ℝ)*t +
      ∑ j, ((Fintype.card (κ j) : ℝ)*t - 1 +
        1 / Polynomial.eval₂ (Nat.castRingHom ℝ) t (hilbertPolynomial (G j))) := by
  have hspan := foxKernel_eq_blocks_of_rowCoverage P generators κ words hP hgen
    relations hpresentation hcover
  have hi := finite_fox_block_inequality P hP generators hgen
    (fun j => globalFoxBlock P generators (words j)) ⊥ ⊥
    (by rw [sup_bot_eq]; exact hspan) bot_le t ht0 ht1
  have hcst := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    global_local_kernel_cost (G j) P (f j) (hlayers j) (hG j) hP
      (localGen j) generators (words j) (hlg j) (hwords j) t ht0 ht1)
  rw [← Finset.sum_mul] at hcst
  by_contra! h
  have hn := mul_nonpos_of_nonpos_of_nonneg h (hilbertPolynomial_eval_pos P t ht0).le
  linarith

end UnitDistance.Octic.Fox
