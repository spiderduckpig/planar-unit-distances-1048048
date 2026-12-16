module

public import UnitDistance.BinaryTower.SixCuts

@[expose] public section

/-!
# Charging any finite set of equations to the full binary series

An index is a translate in Fin 6 together with a nonnegative height.
Height zero denotes the square. At every positive height there is at
most one admissible equation, with its exact multiplicity of bits.
-/
namespace UnitDistance.BinaryTower.Cut
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable (C : Cut) (P : Plan)

def nominal : ℕ → ℚ
  | 0 => P.t^2
  | n+1 => C.weight P.t n

theorem nominal_nonneg (i : ℕ) : 0 ≤ C.nominal P i := by
  cases i with
  | zero => exact pow_nonneg P.pos.le _
  | succ n =>
    simp only [nominal,weight]
    split
    · exact pow_nonneg P.pos.le _
    · exact le_rfl

theorem nominal_sum :
    HasSum (fun i => (C.nominal P i : ℝ)) ((P.t^2+C.total P.t : ℚ) : ℝ) := by
  have h := (hasSum_nat_add_iff (f := fun i => (C.nominal P i : ℝ)) 1).mp
    (show HasSum (fun n => (C.nominal P (n+1) : ℝ)) (C.total P.t : ℝ) from
      C.all_terms P.pos P.lt)
  simpa only [sum_range_one,nominal,Rat.cast_add,add_comm] using h

theorem finite_nominal (T : Finset ℕ) :
    ∑ i ∈ T, C.nominal P i ≤ P.t^2 + C.total P.t := by
  have h := sum_le_hasSum T (fun i _ => (Rat.cast_nonneg (K := ℝ)).mpr
    (C.nominal_nonneg P i)) (C.nominal_sum P)
  exact_mod_cast h

def Accept (i d : ℕ) : Prop :=
  (i = 0 ∧ d = 2) ∨ ∃ m, 0 < i ∧ m % 2 = 1 ∧ C.a * 2^i < C.b * m ∧
    C.b * m ≤ C.a * (2^i+1) ∧ d = ones m

theorem Accept.exact_price {C : Cut} {i d : ℕ} (h : C.Accept i d) (P : Plan) :
    P.t^d = C.nominal P i := by
  rcases h with ⟨rfl,rfl⟩ | ⟨m,hi,hm,ha,hb,rfl⟩
  · rfl
  obtain ⟨rfl,h⟩ := (C.admissible _ _).mp ⟨hm,ha,hb⟩
  cases i with
  | zero => omega
  | succ n => simp [nominal,weight,h]

theorem charge {J : Finset ℕ} {a : ℕ → ℕ} (ι : ℕ → Fin 6 × ℕ)
    (hi : Set.InjOn ι J) (ha : ∀ i ∈ J, C.Accept (ι i).2 (a i)) :
    ∑ i ∈ J, P.t^(a i) ≤ 6*(P.t^2+C.total P.t) := by
  let T := (J.image ι).image Prod.snd
  have ht : J.image ι ⊆ (univ : Finset (Fin 6)) ×ˢ T := by
    intro z hz
    exact mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ hz⟩
  let f (z : Fin 6 × ℕ) := C.nominal P z.2
  calc
    _ = ∑ i ∈ J, f (ι i) := sum_congr rfl (fun i h => (ha i h).exact_price P)
    _ = ∑ z ∈ J.image ι, f z := (sum_image hi).symm
    _ ≤ ∑ z ∈ (univ : Finset (Fin 6)) ×ˢ T, f z :=
      sum_le_sum_of_subset_of_nonneg ht fun _ _ _ => C.nominal_nonneg P _
    _ = 6 * ∑ i ∈ T, C.nominal P i := by
      rw [sum_product]
      simp [f]
    _ ≤ _ := mul_le_mul_of_nonneg_left (C.finite_nominal P _) (by norm_num)

end UnitDistance.BinaryTower.Cut
