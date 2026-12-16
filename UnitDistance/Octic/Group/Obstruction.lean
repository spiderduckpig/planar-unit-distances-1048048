module

public import UnitDistance.Octic.Group.Filtered
public import UnitDistance.Research.Octic

@[expose] public section
set_option autoImplicit false

/-!
# The local-block inequality at 187/1000

The two dyadic groups contribute five degree-one directions, five
degree-two directions and four degree-three directions apiece. The seven
complete tame groups are elementary abelian of rank two. Three involutions
account for the two separate squares at the omitted place and the square
of Frobenius at 7.
-/

noncomputable section
namespace UnitDistance.Octic.Fox

open GroupAugmentation
open scoped Polynomial

abbrev Index := Fin 2 ⊕ Fin 7 ⊕ Fin 3

def arity : Index → ℕ
  | .inl _ => 5
  | .inr (.inl _) => 2
  | .inr (.inr _) => 1

def rank : Index → ℕ
  | .inl _ => 14
  | .inr (.inl _) => 2
  | .inr (.inr _) => 1

def dyadicWeights : Fin 14 → ℕ := ![1,1,1,1,1,2,2,2,2,2,3,3,3,3]

def weight : (j : Index) → Fin (rank j) → ℕ
  | .inl _ => dyadicWeights
  | .inr (.inl _) => fun _ => 1
  | .inr (.inr _) => fun _ => 1

def series (j : Index) : ℕ[X] := ∏ i, (1 + Polynomial.X ^ weight j i)

def cost (j : Index) (t : ℝ) : ℝ :=
  (arity j : ℝ)*t - 1 + 1 / Polynomial.eval₂ (Nat.castRingHom ℝ) t (series j)

theorem series_dyadic (i : Fin 2) :
    series (.inl i) =
      (1 + Polynomial.X)^5 * (1 + Polynomial.X^2)^5 * (1 + Polynomial.X^3)^4 := by
  change (∏ k : Fin 14, (1 + (Polynomial.X : ℕ[X]) ^ dyadicWeights k)) = _
  simp [Fin.prod_univ_succ, dyadicWeights]
  ring

theorem cost_dyadic (i : Fin 2) (t : ℝ) :
    cost (.inl i) t = 5*t-1+1/((1+t)^5*(1+t^2)^5*(1+t^3)^4) := by
  rw [cost, series_dyadic]
  norm_num [arity, Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_X,
    Polynomial.eval₂_mul, Polynomial.eval₂_pow]

theorem cost_tame (i : Fin 7) (t : ℝ) :
    cost (.inr (.inl i)) t = 2*t-1+1/(1+t)^2 := by
  have h : series (.inr (.inl i)) = (1 + Polynomial.X)^2 := by
    change (∏ _ : Fin 2, (1 + (Polynomial.X : ℕ[X])^1)) = _
    simp
  rw [cost, h]
  norm_num [arity, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_one,
    Polynomial.eval₂_X]

theorem cost_cyclic (i : Fin 3) (t : ℝ) (ht : 0 ≤ t) :
    cost (.inr (.inr i)) t = t^2/(1+t) := by
  have h : series (.inr (.inr i)) = 1 + Polynomial.X := by
    change (∏ _ : Fin 1, (1 + (Polynomial.X : ℕ[X])^1)) = _
    simp
  rw [cost, h]
  norm_num [arity, Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_X]
  field_simp
  ring

def coefficient (t : ℝ) : ℝ := 1 - 12*t + ∑ j : Index, cost j t

theorem coefficient_eq (t : ℚ) (ht : 0 ≤ t) :
    coefficient t = (Research.Octic.fox t (Research.Octic.dyadic t) : ℝ) := by
  have ht' : (0:ℝ) ≤ t := by exact_mod_cast ht
  rw [coefficient, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [cost_dyadic, cost_tame, cost_cyclic _ _ ht', Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  unfold Research.Octic.fox Research.Octic.dyadic
  push_cast
  ring

theorem negative : coefficient (187 / 1000) < -3115 / 1000000 := by
  have h := Research.Octic.negative.2.2
  have eq := coefficient_eq (187 / 1000) (by norm_num)
  have hcast := (Rat.cast_lt (K := ℝ)).mpr h
  push_cast at eq hcast
  exact eq.trans_lt hcast

/-- A finite 2-group cannot have this completed presentation and the
specified directions in its actual dimension filtration. -/
theorem no_finite_presentation
    (P : Type) [Group P] [Finite P] (hP : IsPGroup 2 P)
    (g : Fin 12 → P) (hgen : Subgroup.closure (Set.range g) = ⊤)
    (G : Index → Type) [∀ j, Group (G j)] [∀ j, Finite (G j)]
    (localGen : ∀ j, Fin (arity j) → G j) (f : ∀ j, G j →* P)
    (words : ∀ j, Fin (arity j) → FreeGroup (Fin 12))
    (hG : ∀ j, IsPGroup 2 (G j))
    (hlg : ∀ j, Subgroup.closure (Set.range (localGen j)) = ⊤)
    (hwords : ∀ j i, FreeGroup.lift g (words j i) = f j (localGen j i))
    (B : ∀ j, Directions (f j) (weight j))
    (relations : Set (CompletedWords (Fin 12)))
    (hpresentation : CompletedProTwoPresentation P g relations)
    (hcover : CompletedFoxRowCoverage P g (fun j => Fin (arity j)) words relations) :
    False := by
  have h := positive (fun j => Fin (arity j)) g hP hgen G localGen f words hG hlg
    hwords (fun j => (B j).layers) relations hpresentation hcover
    (187 / 1000) (by norm_num) (by norm_num)
  have hp (j : Index) : hilbertPolynomial (G j) = series j := (B j).hilbert (hG j)
  simp only [hp, Fintype.card_fin, Nat.cast_ofNat] at h
  change 0 < coefficient (187/1000) at h
  linarith [negative]

end UnitDistance.Octic.Fox
