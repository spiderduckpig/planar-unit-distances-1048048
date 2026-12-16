module

public import UnitDistance.BinaryTower.StripStableCompletion

/-! Completion of the inclusion of the two rings of integers.
The dimension estimate uses the base-change argument from
Mathlib.NumberTheory.NumberField.Completion.FinitePlace. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 2400000

noncomputable section
open NumberField IsDedekindDomain
open scoped Classical NumberField
namespace UnitDistance.BinaryTower.DirectRelations
open Direct (A B)


namespace Under
open WithZero
open scoped TensorProduct Valued

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]

local instance valuedTopologicalRing (q : HeightOneSpectrum (𝓞 K)) :
    IsTopologicalRing (WithVal (q.valuation K)) :=
  Valued.instIsTopologicalRing (Γ₀ := ℤᵐ⁰)

local instance completedTopologicalRing (q : HeightOneSpectrum (𝓞 K)) :
    IsTopologicalRing (UniformSpace.Completion (WithVal (q.valuation K))) :=
  UniformSpace.Completion.topologicalRing

theorem cont :
    Continuous (algebraMap (WithVal (v.valuation K)) (WithVal (w.valuation L))) :=
  (HeightOneSpectrum.uniformContinuous_algebraMap_liesOver (K:=K) (L:=L) v w).continuous

def incl : v.adicCompletion K →+* w.adicCompletion L :=
  (HeightOneSpectrum.adicCompletion.equiv L w).symm.toRingHom.comp
    ((UniformSpace.Completion.mapRingHom _ (cont v w)).comp
      (HeightOneSpectrum.adicCompletion.equiv K v).toRingHom)

theorem incl_base (x : K) :
    incl v w (algebraMap K _ x) = algebraMap L _ (algebraMap K L x) := by
  let y := (WithVal.equiv (v.valuation K)).symm x
  exact congrArg (HeightOneSpectrum.adicCompletion.ofCompletion (K:=L) (v:=w))
    (UniformSpace.Completion.mapRingHom_coe (cont v w) y)

theorem incl_continuous : Continuous (incl v w) :=
  (HeightOneSpectrum.adicCompletion.continuous_ofCompletion L w).comp
    (UniformSpace.Completion.continuous_map.comp
      (HeightOneSpectrum.adicCompletion.continuous_toCompletion K v))

theorem incl_tower :
    letI := (incl v w).toAlgebra
    IsScalarTower K (v.adicCompletion K) (w.adicCompletion L) := by
  letI := (incl v w).toAlgebra
  apply IsScalarTower.of_algebraMap_eq
  intro x
  exact (IsScalarTower.algebraMap_apply K L _ x).trans (incl_base v w x).symm

theorem incl_smul :
    letI := (incl v w).toAlgebra
    ContinuousSMul (v.adicCompletion K) (w.adicCompletion L) := by
  letI := (incl v w).toAlgebra
  exact continuousSMul_of_algebraMap _ _ (incl_continuous v w)

local notation "Kv" => v.adicCompletion K
local notation "Lw" => w.adicCompletion L

omit [w.asIdeal.LiesOver v.asIdeal] in
theorem rank_le [Algebra Kv Lw] [ContinuousSMul Kv Lw] [IsScalarTower K Kv Lw] :
    Module.finrank Kv Lw ≤ Module.finrank K L := by
  let Φ : Kv ⊗[K] L →ₗ[Kv] Lw := Algebra.TensorProduct.lift (Algebra.algHom Kv Kv Lw)
    (Algebra.algHom K L Lw) (fun _ _ ↦ mul_comm ..) |>.toLinearMap
  have h_dense : DenseRange Φ := by
    apply (w.denseRange_algebraMap L).mono
    rintro _ ⟨l, rfl⟩
    exact ⟨1 ⊗ₜ l, by simp [Φ, Algebra.algHom]⟩
  have hsurj : Function.Surjective Φ := by
    rw [← Set.range_eq_univ, ← Φ.coe_range, ← Φ.range.closed_of_finiteDimensional.closure_eq]
    exact h_dense.closure_range
  exact (LinearMap.finrank_le_finrank_of_surjective hsurj).trans_eq (Module.finrank_baseChange ..)

end Under

end UnitDistance.BinaryTower.DirectRelations
