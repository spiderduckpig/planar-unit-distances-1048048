module

public import UnitDistance.BinaryTower.DirectExtendField
public import UnitDistance.BinaryTower.DirectEstimate

@[expose] public section

/-! Scalar extension for the twelve-coordinate boundary module.
Every binary functional that kills a given filtration level extends to
a functional vanishing at the same level over the larger field. -/
namespace UnitDistance.BinaryTower.DirectGrowth
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open GroupAugmentation
open TenGrowth (k)
noncomputable section
namespace ExtendField

variable {K G : Type} [Field K] [Group G] [Algebra k K]

def extend (K : Type) [Field K] [Algebra k K] (l : A k G →ₗ[k] k) :
    A K G →ₗ[K] K :=
  (Finsupp.linearCombination K (fun g : G => algebraMap k K (l (delta k g)))).comp
    (MonoidAlgebra.coeffLinearEquiv K).toLinearMap

theorem extend_apply (l : A k G →ₗ[k] k) (v : A k G) :
    extend K l (includeK K G v) = algebraMap k K (l v) := by
  induction v using MonoidAlgebra.induction_on with
  | of g =>
    change extend K l (includeK K G (delta k g)) = algebraMap k K (l (delta k g))
    rw [delta_map]
    simp [extend,delta]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | smul c x hx =>
    rcases (by decide : ∀ c : k, c=0 ∨ c=1) c with rfl|rfl <;> simp [hx]

theorem extends_vanish {n : ℕ} {l : A k G →ₗ[k] k} (h : power k G n ≤ LinearMap.ker l) :
    power K G n ≤ LinearMap.ker (extend K l) := by
  rw [full]
  apply Submodule.span_le.mpr
  rintro _ ⟨v,hv,rfl⟩
  rw [SetLike.mem_coe,LinearMap.mem_ker,extend_apply,LinearMap.mem_ker.mp (h hv),map_zero]

abbrev Vec (K G : Type) [Field K] [Group G] := Fin 12 → A K G

def liftVec (K : Type) [Field K] [Algebra k K] (v : SixGrowth.V G) : Vec K G :=
  fun i => includeK K G (v i)

def rows (K G : Type) [Field K] [Group G] (n : ℕ) : Submodule K (Vec K G) :=
  Submodule.pi Set.univ fun _ => power K G (n-1)

omit [Algebra k K] in
theorem row_anti : Antitone (rows K G) := by
  intro i j he v hv r hr
  exact power_antitone K G (Nat.sub_le_sub_right he 1) (hv r hr)

omit [Algebra k K] in
theorem row_mul (n : ℕ) (a : A K G) (ha : a ∈ power K G n)
    (m : ℕ) (v : Vec K G) (hv : v ∈ rows K G m) : a • v ∈ rows K G (m+n) := by
  intro i hi
  exact power_antitone K G (show m+n-1 ≤ n+(m-1) by omega)
    (mul_mem_add K G ha (hv i hi))

theorem dual : Extends (SixGrowth.W G) (rows K G) (liftVec K) (algebraMap k K) := by
  intro n l hl
  let s (i : Fin 12) := l.comp (LinearMap.single k (fun _ : Fin 12 => A k G) i)
  have hs (i : Fin 12) : power k G n ≤ LinearMap.ker (s i) := by
    intro a ha
    apply hl
    intro j _
    change (Pi.single i a : SixGrowth.V G) j ∈ power k G n
    by_cases h : j=i
    · simpa [h] using ha
    simp [Pi.single_eq_of_ne h]
  let f := ∑ i : Fin 12, (extend K (s i)).comp
    (LinearMap.proj i : Vec K G →ₗ[K] A K G)
  refine ⟨f,?_,?_⟩
  · intro v hv
    rw [LinearMap.mem_ker]
    simp only [f,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply]
    apply Finset.sum_eq_zero
    intro i _
    exact LinearMap.mem_ker.mp (extends_vanish (hs i) (hv i trivial))
  intro v
  have hv : (∑ i : Fin 12, s i (v i)) = l v := by
    simp only [s,LinearMap.comp_apply,← map_sum]
    apply congrArg l
    ext i
    simp [Finset.sum_apply,LinearMap.single_apply,Pi.single_apply]
  simp only [f,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,
    liftVec,extend_apply,← map_sum,hv]

end ExtendField
end

end UnitDistance.BinaryTower.DirectGrowth
