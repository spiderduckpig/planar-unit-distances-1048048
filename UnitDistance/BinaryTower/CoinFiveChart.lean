module

public import UnitDistance.BinaryTower.CoinFiveDigits
public import UnitDistance.BinaryTower.DirectExtendRows
public import UnitDistance.BinaryTower.DirectCoordinates
public import Mathlib.Algebra.CharP.Algebra

@[expose] public section

/-! One inertia letter at any origin suffices to extract the quadratic
relations from a direct Taylor chart. Its tangent coordinates are the
only arithmetic input to this step. -/
namespace UnitDistance.BinaryTower.CoinFive
open GroupAugmentation Module
open TenGrowth (k layer Coeff letter evaluate)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open DirectGrowth.ExtendField (extend includeK extend_apply extends_vanish)
open DirectCode (Chart Fox)
variable {F G : Type} [Field F] [Algebra k F] [Group G] {m : ℕ}
  {v : Fin m → G} {a : Fin m → F}

/-- The extension-field tangent vector in the original generators. -/
def tangent (v : Fin m → G) (a : Fin m → F) : A F G :=
  ∑ i, a i • includeK F G (letter v i)

theorem test_square (l : Module.Dual k (A k G)) :
    extend F l (tangent v a * tangent v a) =
      ∑ ij : Fin m × Fin m, l (letter v ij.1 * letter v ij.2) • (a ij.1 * a ij.2) := by
  simp only [tangent,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum,map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc,mul_smul_comm,← mul_smul,← map_mul,map_smul,extend_apply,
    smul_eq_mul,Algebra.smul_def,mul_comm]

theorem pole_of_square (h : tangent v a * tangent v a ∈ power F G 3) : PoleZero v a := by
  intro l hl
  have hk : power k G 3 ≤ LinearMap.ker l := fun _ hx =>
    LinearMap.mem_ker.mpr (((power k G 3).mem_dualAnnihilator l).mp hl _ hx)
  rw [← test_square]
  exact LinearMap.mem_ker.mp (extends_vanish hk h)

omit [Algebra k F] in
theorem swap_square {x y : A F G} (hx : x ∈ power F G 1) (hs : x*x ∈ power F G 3)
    (hd : x-y ∈ power F G 2) : y*y ∈ power F G 3 := by
  have hy : y ∈ power F G 1 := by
    simpa using (power F G 1).sub_mem hx (power_succ_le F G 1 hd)
  have hh := (power F G 3).add_mem (mul_mem_add F G hd hx) (mul_mem_add F G hy hd)
  rw [sub_mul,mul_sub,sub_add_sub_cancel] at hh
  simpa using (power F G 3).sub_mem hs hh

variable {U V : Type} [Ring U] [AddCommGroup V] [Module (A F G) V]
    {W : ℕ → AddSubgroup U} {H : ℕ → AddSubgroup V} {D : Fox W H (A F G)}
    {x : ℕ → U} {u : U} {L f : ℕ} [CharP F 2]

omit [Algebra k F] in
theorem chart_square
    (p : Chart D (fun n => (power F G n).toAddSubgroup) x u L f)
    (j : ℕ) : D.ev (x j) * D.ev (x j) ∈ power F G 3 := by
  let _ : CharP (A F G) 2 := charP_of_injective_algebraMap (algebraMap F (A F G)).injective 2
  have hf : 0 < f := by have := p.dyad; omega
  let B := j + (L+30)*f
  have hB : L+30 ≤ B :=
    (Nat.le_mul_of_pos_right _ hf).trans (Nat.le_add_left _ j)
  have he : B ≡ j [MOD f] := by
    unfold B Nat.ModEq
    simp
  have hs : D.ev (x B) * D.ev (x B) ∈ power F G 3 :=
    DirectCode.Symbols.tangent_square p.image p.large hB (p.squares _)
  have hd : D.ev (x B) - D.ev (x j) ∈ power F G 2 :=
    DirectCode.Symbols.orbit p.image hf p.cycle he
  exact swap_square (p.image.letters B) hs hd

variable {Q : Type} [Group Q] {w : Fin m → Q}

/-- Only the induced tangent map is specified. No injectivity or
surjectivity of the homomorphism on groups is required. -/
theorem pole_of_chart
    (p : Chart D (fun n => (power F G n).toAddSubgroup) x u L f)
    (q : G →* Q) {j : ℕ}
    (h : induced F G q (D.ev (x j)) - tangent w a ∈ power F Q 2) : PoleZero w a := by
  apply pole_of_square
  have hs := induced_mem_power F G q 3 _ (chart_square p j)
  rw [map_mul] at hs
  exact swap_square (induced_mem_power F G q 1 _ (p.image.letters j)) hs h

def rows_of_chart8
    (p : Chart D (fun n => (power F G n).toAddSubgroup) x u L 8)
    (q : G →* Q) {j : ℕ} {v : Fin 9 → Q} (hv : Subgroup.closure (Set.range v) = ⊤)
    {a : Fin 9 → F} (h : induced F G q (D.ev (x j)) - tangent v a ∈ power F Q 2)
    (coord : F →ₗ[k] Vec 8) (ha : ∀ i, coord (a i) = bits 8 (digit8 i)) : Rows v 8 :=
  rows8 hv (pole_of_chart p q h) coord ha

/-- The digit column in any independent eight-element family, which
may in particular be a Frobenius translate of a residue basis. -/
def column (b : Fin 8 → F) (i : Fin 9) : F :=
  Fintype.linearCombination k b (bits 8 (digit8 i))

def rows_of_basis8
    (p : Chart D (fun n => (power F G n).toAddSubgroup) x u L 8)
    (q : G →* Q) {j : ℕ} {v : Fin 9 → Q} (hv : Subgroup.closure (Set.range v) = ⊤)
    {b : Fin 8 → F} (hb : LinearIndependent k b)
    (h : induced F G q (D.ev (x j)) - tangent v (column b) ∈ power F Q 2) : Rows v 8 :=
  rows_of_chart8 p q hv h (Fintype.linearCombination k b).leftInverse (fun _ =>
    LinearMap.leftInverse_apply_of_inj
      (LinearMap.ker_eq_bot.mpr hb.fintypeLinearCombination_injective) _)

end
end UnitDistance.BinaryTower.CoinFive
