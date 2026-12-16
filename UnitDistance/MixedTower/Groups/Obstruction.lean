module

public import UnitDistance.MixedTower.Groups.Blocks
public import UnitDistance.MixedTower.Groups.Native

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! # The infinitude test in the actual direct sum of local kernels -/

noncomputable section
namespace UnitDistance.MixedTower.Groups.Blocks
open GroupAugmentation FilteredHilbert
open Octic.Short (K R)
open scoped Polynomial

def series (j : Index) : ℕ[X] := ∏ i, (1 + Polynomial.X ^ weight j i)

def cost (j : Index) (t : ℝ) : ℝ :=
  (arity j : ℝ)*t - 1 + 1 / Polynomial.eval₂ (Nat.castRingHom ℝ) t (series j)

def dyadic (q : Bool) (t : ℝ) : ℝ :=
  4*t - 1 + 1/((1+t)^4*(1+t^2)^4*(1+t^3)*(1+t^4)^2*
    (if q then (1+t^3)*(1+t^4) else 1))

theorem series_dyadic (i : Fin 4) :
    series (dy i) =
      (1 + Polynomial.X)^4 * (1 + Polynomial.X^2)^4 * (1 + Polynomial.X^3) *
       (1 + Polynomial.X^4)^2 *
       (if quaternion i then (1 + Polynomial.X^3)*(1 + Polynomial.X^4) else 1) := by
  change (∏ k : Fin (if quaternion i then 13 else 11),
    (1 + (Polynomial.X : ℕ[X]) ^ weights (quaternion i) k)) = _
  cases quaternion i <;> simp [Fin.prod_univ_succ, weights] <;> ring

theorem cost_dyadic (i : Fin 4) (t : ℝ) :
    cost (.inl i) t = dyadic (quaternion i) t := by
  change cost (dy i) t = _
  rw [cost, series_dyadic,dyadic]
  split <;> norm_num [arity, dy, Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_X,
    Polynomial.eval₂_mul, Polynomial.eval₂_pow]

theorem cost_tame (i : Fin 3) (t : ℝ) :
    cost (.inr (.inl i)) t = 2*t-1+1/(1+t)^2 := by
  have h : series (.inr (.inl i)) = (1 + Polynomial.X)^2 := by
    change (∏ _ : Fin 2, (1 + (Polynomial.X : ℕ[X])^1)) = _
    simp
  rw [cost, h]
  norm_num [arity, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_one,
    Polynomial.eval₂_X]

theorem cost_cyclic (i : Fin 4) (t : ℝ) (ht : 0 ≤ t) :
    cost (.inr (.inr i)) t = t^2/(1+t) := by
  have h : series (.inr (.inr i)) = 1 + Polynomial.X := by
    change (∏ _ : Fin 1, (1 + (Polynomial.X : ℕ[X])^1)) = _
    simp
  rw [cost, h]
  norm_num [arity, Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_X]
  field_simp
  ring

def coefficient (t : ℝ) : ℝ := 1 - 11*t + (∑ j : Index, cost j t) -
  t^2 * (1-(t/(1+t))^4)

theorem coefficient_eq (t : ℝ) (ht : 0 ≤ t) :
    coefficient t = 1 - 11*t + 2 * (dyadic true t + dyadic false t) +
     3 * (2*t-1+1/(1+t)^2) + 4 * (t^2/(1+t)) - t^2 * (1-(t/(1+t))^4) := by
  rw [coefficient, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [cost_tame,cost_cyclic _ _ ht,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul, cost_dyadic]
  simp [Fin.sum_univ_succ,quaternion]
  ring

theorem negative : coefficient (399/2000) < 0 := by
  rw [coefficient_eq _ (by norm_num)]
  norm_num [dyadic]

variable {P : Type} [Group P] [Finite P] (g : Letters → P) (w : Words)

def asPi (n : ℕ) : source g w n ≃ₗ[K] (∀ j : Index, foxKernelPower P (gen g w j) n) where
  toFun x j := ⟨x.val j,(mem_source g w _ _).mp x.property j⟩
  invFun x := ⟨fun j => x j,(mem_source g w _ _).mpr fun j => (x j).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rank_source (n : ℕ) :
    Module.finrank K (source g w n) = ∑ j, Module.finrank K (foxKernelPower P (gen g w j) n) := by
  rw [(asPi g w n).finrank_eq, Module.finrank_pi_fintype]

theorem value_source (N : ℕ) (t : ℝ) :
    value K (Rows P) (source g w) N t =
      ∑ j, value K (Fin (arity j) → R P) (foxKernelPower P (gen g w j)) N t := by
  unfold value
  simp only [rank_source,Nat.cast_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]

variable (A : Dyadics) (f : ∀ j, LocalGroup A j →* P)
    (hw : ∀ j i, FreeGroup.lift g (w j i) = f j (localGen A j i))
    (hp : IsPGroup 2 P) (hdet : Detected A f)

include hw hp hdet

theorem value_eq (t : ℝ) (ht : 0 ≤ t) :
    value K (Rows P) (source g w) (Nat.card P+1) t =
      (∑ j, cost j t) * Polynomial.eval₂ (Nat.castRingHom ℝ) t (hilbertPolynomial P) := by
  rw [value_source,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨B⟩ := hdet j
  have he := jennings_induced_kernel_cost (LocalGroup A j) P (f j) B.layers
    (localIsTwo A j) hp (localGen A j) (localGen_top A j) t ht
  have hj : hilbertPolynomial (LocalGroup A j) = series j := B.hilbert (localIsTwo A j)
  simp only [hj, Fintype.card_fin] at he
  rw [show gen g w j = (fun i => f j (localGen A j i)) from funext (hw j)]
  exact he

theorem obstruction (hg : Subgroup.closure (Set.range g) = ⊤)
    (hspan : (foxMap K P g).ker = ⨆ j, globalFoxBlock P g (w j))
    (a : Exact g w) : False := by
  let t : ℝ := 399/2000
  have h := cost_le g w hp hg hspan a t (by norm_num [t]) (by norm_num [t])
  rw [value_eq g w A f hw hp hdet t (by norm_num [t])] at h
  have hz := mul_nonpos_of_nonpos_of_nonneg
    (show coefficient t ≤ 0 from negative.le)
    (hilbertPolynomial_eval_pos P t (by norm_num [t])).le
  unfold coefficient at hz
  linarith only [h,hz]

end UnitDistance.MixedTower.Groups.Blocks
