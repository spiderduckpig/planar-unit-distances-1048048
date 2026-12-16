module

public import UnitDistance.BinaryTower.CoinFiveCoverCut
public import UnitDistance.BinaryTower.DirectRestriction
public import UnitDistance.BinaryTower.MarkStageComplete

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

/-! Pull the finite quotients of the marked group back to the global
Galois group. The extra step in the square series retains every elementary
sign annihilating the local relations, including at stage zero. -/

noncomputable section
namespace UnitDistance.BinaryTower.ProfileDirect.MarkStage

open scoped Classical
open UnitDistance.ArithmeticProP
open Direct (B)
open DirectRelations.Eleven (Γ Omega χ V V_sq)
open CoinFive

variable (ℓ : Fin 2 → Set Γ) (P : DirectRelations.Eleven.Presentation) (n : ℕ)
local notation "H" => Cover.Cut ℓ markedFrob
local notation "P₀" => Cover.project ℓ markedFrob

def stageU : OpenNormalSubgroup Γ where
  toSubgroup := Cover.pullback P₀ n
  isOpen' := Cover.pullback_open P₀ ((P₀).comp P.π)
    ((Cover.project_onto ℓ markedFrob).comp P.onto) n
  isNormal' := Cover.pullback_normal P₀ n

theorem stage_keeps
    (hl : ∀ j, ∀ x ∈ ℓ j, ∀ i : Fin 9, (χ x).toAdd (Fin.castAdd 2 i) = 0) :
    ∀ i : Fin 9, Keeps (stageU ℓ P n) (Fin.castAdd 2 i) := by
  intro i
  let b : V →ₜ* Multiplicative (ZMod 2) :=
    { toFun := fun v => Multiplicative.ofAdd (v.toAdd (Fin.castAdd 2 i))
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_of_discreteTopology }
  let f := b.comp χ
  have he (x : Γ) : f x ^ 2 = 1 := by
    change b (χ x) ^ 2 = 1
    rw [← map_pow,V_sq,map_one]
  have hk : (P₀).toMonoidHom.ker ≤ f.toMonoidHom.ker := by
    rw [Cover.project_ker]
    change Cover.kernel ℓ markedFrob ≤ f.toMonoidHom.ker
    refine Cover.ker_le ℓ markedFrob f ?_ (fun j => he (markedFrob j))
    intro j x hx
    exact congrArg Multiplicative.ofAdd (hl j x hx i)
  intro g hg
  have hh : f g = 1 :=
    Cover.pullback_le P₀ (Cover.project_onto ℓ markedFrob) f he hk n hg
  exact congrArg Multiplicative.toAdd hh

theorem stage_conditions (C : Lift)
    (hl : ∀ j, ∀ x ∈ ℓ j, ∀ i : Fin 9, (χ x).toAdd (Fin.castAdd 2 i) = 0)
    (hσ : ∀ x, P₀ x = 1 → P₀ (C.action x) = 1)
    (hd : ∀ j, Factors (P₀).toMonoidHom j) :
    Conditions (stageU ℓ P n) C := by
  have hk : (P₀).toMonoidHom.ker ≤ (stageU ℓ P n : Subgroup Γ) :=
    Cover.ker_le_pullback P₀ n
  have h := stage_keeps ℓ P n hl
  refine ⟨?_,h 0,?_,?_,?_⟩
  · intro g hg
    exact Cover.pullback_stable P₀ (Cover.project_onto ℓ markedFrob)
      ⟨C.σ.toMonoidHom,C.continuous⟩ hσ n hg
  · intro i
    exact h ⟨i.val + 5,by omega⟩
  · intro i
    exact keep_square (P₀).toMonoidHom _ hk _ (Cover.project_sq ℓ markedFrob i)
  · intro i
    exact keep_break (P₀).toMonoidHom _ hk (DirectRelations.dyads i) (hd i)

attribute [local instance] finite galois number

theorem stage_q :
    ∃ q : H →ₜ* Gal(field (stageU ℓ P n)/B),
      Function.Surjective q ∧ q.toMonoidHom.ker = Cover.level H (n+1) ∧
      ∀ g : Γ, q (P₀ g) =
        openNormalQuotientEquivFiniteGaloisField B Omega (stageU ℓ P n)
          (projection (stageU ℓ P n) g) := by
  let U := stageU ℓ P n
  let : DiscreteTopology (Γ ⧸ (U : Subgroup Γ)) :=
    QuotientGroup.discreteTopology U.toOpenSubgroup.isOpen
  let e : (Γ ⧸ (U : Subgroup Γ)) ≃* Gal(field U/B) :=
    openNormalQuotientEquivFiniteGaloisField B Omega U
  let g : Γ →ₜ* Gal(field U/B) :=
    (⟨e.toMonoidHom,continuous_of_discreteTopology⟩ :
      (Γ ⧸ (U : Subgroup Γ)) →ₜ* Gal(field U/B)).comp
      ⟨projection U,QuotientGroup.continuous_mk⟩
  have hg : Function.Surjective g := e.surjective.comp (QuotientGroup.mk'_surjective _)
  have hk : g.toMonoidHom.ker = Cover.pullback P₀ n := by
    ext x
    change e (projection U x) = 1 ↔ x ∈ (U : Subgroup Γ)
    rw [← e.map_one,e.injective.eq_iff]
    exact QuotientGroup.eq_one_iff x
  exact Cover.realize P₀ (Cover.project_onto ℓ markedFrob) g hg hk

end UnitDistance.BinaryTower.ProfileDirect.MarkStage
