module

public import UnitDistance.BinaryTower.MarkStageAdic
public import UnitDistance.BinaryTower.MarkStageRefine
public import UnitDistance.BinaryTower.DirectRestriction
public import UnitDistance.RelativeCompletionContinuity
public import UnitDistance.Upstream.Yamaguchi.ClassFieldTheory.AlgebraicNumberTheory.SUnit.GaloisAction

/-! The semilinear equivalence between the completions over conjugate primes.
Adapted from MixedTower.Base.Conjugation.Completion. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 480000

noncomputable section
open NumberField IsDedekindDomain
open scoped Classical NumberField
namespace UnitDistance.BinaryTower.ProfileDirect.MarkStage
open Direct (A B)
open DirectRelations (Support)
open DirectRelations.Eleven (Γ Omega)

namespace Transport
open WithZero UnitDistance.RelativeCompletion

abbrev Prime := HeightOneSpectrum (𝓞 B)
abbrev complete (v : Prime) := v.adicCompletion B
abbrev mate (v : Prime) := finitePlaceEquiv A B Direct.j v

variable (v w : Prime) (hw : mate v = w)

private theorem move {R T : Type} [Field R] [Field T] [NumberField R] [NumberField T]
    [Algebra R T] (τ : T ≃ₐ[R] T) (v w : HeightOneSpectrum (𝓞 T))
    (h : finitePlaceEquiv R T τ v = w) (x : T) :
    w.valuation T (τ x) = v.valuation T x := by
  rw [← h]
  exact valuation_finitePlaceEquiv R T τ v x

include hw in
theorem j_valuation (x : B) : w.valuation B (Direct.j x) = v.valuation B x := by
  have h := move (R:=A) (T:=B) Direct.j v w
  unfold mate at hw
  exact h hw x

def valuedJ : WithVal (v.valuation B) ≃+* WithVal (w.valuation B) :=
  WithVal.congr (v.valuation B) (w.valuation B) Direct.j.toRingEquiv

include hw

theorem valuedJ_continuous : Continuous (valuedJ v w) := by
  apply continuous_of_valuation_preserving (valuedJ v w).toRingHom
  · exact (v.valuation_surjective B).comp (WithVal.equiv (v.valuation B)).surjective
  · exact fun x => j_valuation v w hw (WithVal.equiv _ x)

theorem valuedJ_symm_continuous : Continuous (valuedJ v w).symm := by
  apply continuous_of_valuation_preserving (valuedJ v w).symm.toRingHom
  · exact (w.valuation_surjective B).comp (WithVal.equiv (w.valuation B)).surjective
  · intro x
    change v.valuation B (Direct.j.symm (WithVal.equiv _ x)) = w.valuation B (WithVal.equiv _ x)
    simpa only [AlgEquiv.apply_symm_apply] using
      (j_valuation v w hw (Direct.j.symm (WithVal.equiv _ x))).symm

local instance valuedCopyTopologicalRing (q : Prime) :
    IsTopologicalRing (WithVal (q.valuation B)) :=
  Valued.instIsTopologicalRing (Γ₀ := ℤᵐ⁰)

local instance completedCopyTopologicalRing (q : Prime) :
    IsTopologicalRing (UniformSpace.Completion (WithVal (q.valuation B))) :=
  UniformSpace.Completion.topologicalRing

def localJ : complete v ≃+* complete w :=
  (HeightOneSpectrum.adicCompletion.equiv B v).trans
    ((UniformSpace.Completion.mapRingEquiv (valuedJ v w)
      (valuedJ_continuous v w hw) (valuedJ_symm_continuous v w hw)).trans
      (HeightOneSpectrum.adicCompletion.equiv B w).symm)

theorem localJ_base (x : B) :
    localJ v w hw (algebraMap B _ x) = algebraMap B _ (Direct.j x) := by
  let y := (WithVal.equiv (v.valuation B)).symm x
  exact congrArg (HeightOneSpectrum.adicCompletion.ofCompletion (K:=B) (v:=w))
    (UniformSpace.Completion.mapRingHom_coe (valuedJ_continuous v w hw) y)

theorem localJ_continuous : Continuous (localJ v w hw) :=
  (HeightOneSpectrum.adicCompletion.continuous_ofCompletion B w).comp
    (UniformSpace.Completion.continuous_map.comp
      (HeightOneSpectrum.adicCompletion.continuous_toCompletion B v))

theorem localJ_symm_continuous : Continuous (localJ v w hw).symm :=
  (HeightOneSpectrum.adicCompletion.continuous_ofCompletion B v).comp
    (UniformSpace.Completion.continuous_map.comp
      (HeightOneSpectrum.adicCompletion.continuous_toCompletion B w))

def localClosureJ : AlgebraicClosure (complete v) ≃+* AlgebraicClosure (complete w) :=
  IsAlgClosure.equivOfEquiv _ _ (localJ v w hw)

theorem localClosureJ_base (x : complete v) :
    localClosureJ v w hw (algebraMap (complete v) _ x) =
      algebraMap (complete w) _ (localJ v w hw x) :=
  IsAlgClosure.equivOfEquiv_algebraMap _ _ _ _

end Transport

end UnitDistance.BinaryTower.ProfileDirect.MarkStage
