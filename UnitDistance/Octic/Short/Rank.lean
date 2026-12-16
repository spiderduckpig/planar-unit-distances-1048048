module

public import UnitDistance.Octic.Short.Contraction

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! # Dimension and shift bookkeeping for actual submodules -/

noncomputable section
namespace UnitDistance.Octic.Short

section Dimensions

variable {V W : Type} [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

def rd (U : Submodule K V) : ℝ := Module.finrank K U

@[simp] theorem rd_bot : rd (⊥ : Submodule K V) = 0 := by simp [rd]

variable [FiniteDimensional K V] [FiniteDimensional K W]

theorem rd_mono {U U' : Submodule K V} (h : U ≤ U') : rd U ≤ rd U' := by
  unfold rd
  exact_mod_cast Submodule.finrank_mono h

theorem rd_sup (U Z : Submodule K V) :
    rd (U ⊔ Z) + rd (U ⊓ Z) = rd U + rd Z := by
  unfold rd
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U Z

theorem rd_map (f : V →ₗ[K] W) (U : Submodule K V) :
    rd (U.map f) + rd (U ⊓ f.ker) = rd U := by
  unfold rd
  exact_mod_cast FilteredHilbert.finrank_map_add_inf_ker K V W f U

theorem rd_relative (f : V →ₗ[K] W) (U : Submodule K V) (Z : Submodule K W) :
    rd (U.map f ⊔ Z) - rd Z = rd U - rd (U ⊓ Z.comap f) := by
  have h := rd_sup (U.map f) Z
  rw [Submodule.map_inf_eq_map_inf_comap] at h
  have h' := rd_map f (U ⊓ Z.comap f)
  have hk : f.ker ≤ Z.comap f := by
    intro x hx
    change f x = 0 at hx
    exact show f x ∈ Z by rw [hx]; exact Z.zero_mem
  rw [inf_assoc,inf_eq_right.mpr hk] at h'
  linarith [rd_map f U]

end Dimensions

/-- Weighted sum over a single common cutoff. -/
def series (N : ℕ) (t : ℝ) (d : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, d n * t^n

variable (N : ℕ) (t : ℝ) {a b : ℕ → ℝ}

theorem series_mono (ht : 0 ≤ t) (h : ∀ n, a n ≤ b n) :
    series N t a ≤ series N t b :=
  Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (h n) (pow_nonneg ht _)

theorem series_sub (a b : ℕ → ℝ) :
    series N t (fun n => a n - b n) = series N t a - series N t b := by
  simp [series, sub_mul, Finset.sum_sub_distrib]

theorem series_add (a b : ℕ → ℝ) :
    series N t (fun n => a n + b n) = series N t a + series N t b := by
  simp [series, add_mul, Finset.sum_add_distrib]

theorem series_pad (d : ℕ) (ha : ∀ n, N ≤ n → a n = 0) :
    series (N+d) t a = series N t a := by
  rw [series,Finset.sum_range_add,series]
  simp [ha]

theorem series_shift (d : ℕ) (ha : ∀ n, N ≤ n → a n = 0) :
    series N t a = series d t a + t^d * series N t (fun n => a (n+d)) := by
  rw [← series_pad N t d ha, Nat.add_comm N, series, Finset.sum_range_add, series, series,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  rw [pow_add,Nat.add_comm d n]
  ring

theorem series_shift_upper (ht : 0 ≤ t) (d : ℕ) (ha : ∀ n, N ≤ n → a n = 0)
    (h0 : ∀ n, n < d → a n = 0) (h : ∀ n, a (n+d) ≤ b n) :
    series N t a ≤ t^d * series N t b := by
  have hzero : series d t a = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [h0 i (Finset.mem_range.mp hi),zero_mul]
  rw [series_shift N t d ha,hzero,zero_add]
  exact mul_le_mul_of_nonneg_left (series_mono _ _ ht h) (pow_nonneg ht _)

theorem series_shift_lower (ht : 0 ≤ t) (d : ℕ) (ha : ∀ n, N ≤ n → a n = 0)
    (h0 : ∀ n, 0 ≤ a n) (h : ∀ n, b n ≤ a (n+d)) :
    t^d * series N t b ≤ series N t a := by
  have hz : 0 ≤ series d t a :=
    Finset.sum_nonneg fun i _ => mul_nonneg (h0 i) (pow_nonneg ht i)
  rw [series_shift N t d ha]
  exact le_add_of_nonneg_of_le hz
    (mul_le_mul_of_nonneg_left (series_mono _ _ ht h) (pow_nonneg ht _))

end UnitDistance.Octic.Short
