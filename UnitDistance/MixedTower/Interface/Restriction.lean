module

public import UnitDistance.MixedTower.Base.Labels.Completion
public import UnitDistance.MixedTower.Base.Labels.Quadratic
public import UnitDistance.MixedTower.Base.Character
public import UnitDistance.Upstream.Yamaguchi.SawinTotallyRealTowers.UnramifiedProPRelationRank.Radical.FinitePlaceDecompositionAdicEquiv

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Local and global actions on the chosen radicals

Use the chosen decomposition isomorphism to restrict the absolute
Galois group of each concrete completion. This fixes the compatibility
of local quadratic readings with the single global Kummer map.
-/

noncomputable section
namespace UnitDistance.MixedTower.Interface

open ClassFieldTower.Martinet.Shafarevich UnitDistance.Sqrt241.ProP
open UnitDistance.Multiquadratic Base

variable {B : Type} [Field B] [NumberField B] (v : Base.Place B)

abbrev Abs := Gal(AlgebraicClosure (completion v)/completion v)
abbrev embed := finitePlaceAlgebraicClosureEmbedding B v

def decomp : Abs v ≃ₜ* finitePlaceAbsoluteDecompositionGroup B v :=
  ((finitePlaceDecompositionAdicContinuousMulEquiv B v).trans
    (absoluteGaloisGroupContinuousMulEquiv (completion v))).symm

def absolute : Abs v →ₜ* Field.absoluteGaloisGroup B :=
  (finitePlaceAbsoluteDecompositionInclusion B v).comp
    ⟨(decomp v).toMonoidHom, (decomp v).continuous⟩

def restrict : Abs v →ₜ* Base.Γ B :=
  (absoluteToMaximalProPOutside B 2 (Base.S B)).comp (absolute v)

theorem absolute_action (g : Abs v) (x : AlgebraicClosure B) :
    g (embed v x) = embed v ((absoluteGaloisGroupContinuousMulEquiv B (absolute v g)) x) := by
  have he := finitePlaceAlgebraicClosureEmbedding_action B v (decomp v g) x
  change ((decomp v).symm (decomp v g)) (embed v x) = _ at he
  rw [ContinuousMulEquiv.symm_apply_apply] at he
  exact he

theorem restrict_action (g : Abs v) (x : Base.Omega B) :
    g (embed v x) = embed v (restrict v g x) := by
  rw [absolute_action]
  exact (congrArg (embed v) (absoluteToMaximalProPOutside_apply B 2 (Base.S B)
    (absolute v g) x)).symm

theorem embed_base (x : B) :
    embed v (algebraMap B _ x) = algebraMap (completion v) _ (algebraMap B (completion v) x) :=
  finitePlaceAlgebraicClosureEmbedding_algebraMap B v x

theorem label (D : Base.Data B) (g : Abs v) (k : Fin 11) (e : ZMod 2)
    (h : Base.Labels.Reads g (algebraMap B (completion v) (D.d k)) e) :
    (D.χ (restrict v g)).toAdd k = e := by
  have hz : (embed v (D.root k))^2 =
      algebraMap (completion v) _ (algebraMap B (completion v) (D.d k)) := by
    rw [← map_pow, ← embed_base]
    exact congrArg (embed v) (UnitDistance.Sqrt241.Relation.sqrtRoot_sq (D.d k))
  have hne : embed v (D.root k) ≠ 0 :=
    (map_ne_zero_iff _ (embed v).injective).mpr
      (show (D.root k : AlgebraicClosure B) ≠ 0 from fun he => D.root_ne k (Subtype.ext he))
  have ha := h _ hz
  rw [restrict_action,D.χ_action] at ha
  apply binarySign_injective (E := AlgebraicClosure (completion v))
  apply mul_right_cancel₀ hne
  have hm (n : ℤ) : ((n : Base.Omega B) : AlgebraicClosure B) = (n : AlgebraicClosure B) :=
    map_intCast (Base.Omega B).val n
  simpa only [IntermediateField.coe_mul,binarySign,hm,map_mul,map_intCast] using ha

end UnitDistance.MixedTower.Interface
