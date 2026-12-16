module

public import UnitDistance.BinaryTower.CoinFiveCoverRows

@[expose] public section

/-! The padded completed Fox derivative on the actual eleven-generator
free pro-two group. Factoring the finite affine test gives continuity
and independence of the chosen completed representatives. -/
namespace UnitDistance.BinaryTower.CoinFive.Cover
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

open GroupAugmentation
open FiniteFreeProTwo (Carrier generator isFree)
open SixGrowth (V W row boundary)
set_option backward.isDefEq.respectTransparency false
local notation "k" => ZMod 2
abbrev Source := Carrier 11
abbrev gen := generator 11
abbrev Words := CompletedWords (Fin 11)
abbrev evaluate := completionMap gen

theorem eval_surj : Function.Surjective evaluate :=
  completionMap_surjective _ (isFree 11).generates_range

def representative : Source → Words := Function.surjInv eval_surj

theorem eval_representative (r : Source) : evaluate (representative r) = r :=
  Function.rightInverse_surjInv eval_surj r

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G]

def D (f : Source →ₜ* G) (r : Source) : V G :=
  pad (completedFoxDerivative G (fun i => f (gen i)) (representative r))

variable (f : Source →ₜ* G) (hg : IsPGroup 2 G)
include hg

theorem D_finite :
    ∃ ψ : Source →ₜ* ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (FoxAffine k G (ι := Fin 11))),
      (∀ r : Words, ψ (evaluate r) = completedFoxLift G (fun i => f (gen i)) r) ∧
      ∀ x, D f x = pad (ψ x).left.toAdd := by
  obtain ⟨ψ,hψ⟩ := exists_finite_evaluation_factor gen (isFree 11)
    (FoxAffine k G (ι := Fin 11)) (foxAffine_isTwoGroup G hg)
    (foxLift k G (fun i => f (gen i)))
  refine ⟨ψ,hψ,fun x => ?_⟩
  have hx := hψ (representative x)
  rw [show completionMap gen (representative x) = x from eval_representative x] at hx
  rw [hx]
  rfl

theorem D_completed (r : Words) :
    D f (evaluate r) = pad (completedFoxDerivative G (fun i => f (gen i)) r) := by
  obtain ⟨ψ,hψ,he⟩ := D_finite f hg
  rw [he,hψ]
  rfl

theorem D_continuous [TopologicalSpace (V G)] : Continuous (D f) := by
  obtain ⟨ψ,_,he⟩ := D_finite f hg
  rw [funext he]
  exact (continuous_of_discreteTopology (f := fun z :
    ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (FoxAffine k G (ι := Fin 11))) =>
    pad z.left.toAdd)).comp ψ.continuous

theorem D_closed (T : Set (V G)) : IsClosed (D f ⁻¹' T) := by
  obtain ⟨ψ,_,he⟩ := D_finite f hg
  rw [funext he]
  exact (isClosed_discrete {z :
    ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (FoxAffine k G (ι := Fin 11))) |
      pad z.left.toAdd ∈ T}).preimage ψ.continuous

theorem D_gen (i : Fin 11) : D f (gen i) = pad (Pi.single i 1) := by
  have he : evaluate (wordCompletion _ (FreeGroup.of i)) = gen i := completionMap_generator _ _
  rw [← he,D_completed f hg,completedFoxDerivative_word,foxDerivative_of]
  congr 1
  funext j
  by_cases h : j = i <;> simp [h]

theorem D_one : D f 1 = 0 := by
  simpa using D_completed f hg 1

variable [DiscreteTopology G]

omit hg in
theorem eval_eq (r : Words) :
    completedWordEvaluation G (fun i => f (gen i)) r = f (evaluate r) :=
  evaluation (ContinuousMonoidHom.id Source) f r

theorem D_mul (x y : Source) (i : Fin 12) :
    D f (x*y) i = D f x i + delta k (f x)*D f y i := by
  obtain ⟨r,rfl⟩ := eval_surj x
  obtain ⟨s,rfl⟩ := eval_surj y
  rw [← map_mul,D_completed f hg,D_completed f hg,D_completed f hg]
  cases i using Fin.lastCases <;> simp only [pad,LinearMap.coe_mk,AddHom.coe_mk,Fin.snoc_last,Fin.snoc_castSucc,
    completedFoxDerivative_mul,eval_eq,mul_zero,add_zero]

theorem D_inv (x : Source) (i : Fin 12) :
    D f x⁻¹ i = -(delta k (f x)⁻¹ * D f x i) := by
  obtain ⟨r,rfl⟩ := eval_surj x
  rw [← map_inv,D_completed f hg,D_completed f hg]
  cases i using Fin.lastCases <;> simp only [pad,LinearMap.coe_mk,AddHom.coe_mk,Fin.snoc_last,Fin.snoc_castSucc,
    completedFoxDerivative_inv,eval_eq,mul_zero,neg_zero]

theorem D_conj (x y : Source) (hy : f y = 1) :
    D f (x*y*x⁻¹) = row (D f y) (delta k (f x)) := by
  funext i
  simp only [D_mul f hg,D_inv f hg,map_mul,hy,mul_one,mul_neg,
    ← mul_assoc,delta_mul,mul_inv_cancel,delta_one,one_mul]
  change D f x i + _ + -(D f x i) = delta k (f x) * D f y i
  abel

end
end UnitDistance.BinaryTower.CoinFive.Cover
