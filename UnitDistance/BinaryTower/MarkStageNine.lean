module

public import UnitDistance.BinaryTower.MarkStageSource
public import UnitDistance.BinaryTower.MarkStagePull
public import UnitDistance.BinaryTower.CoinFiveReadings

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

/-! On each finite stage the first nine sign characters descend and are
dual to the nine surviving source generators. -/

noncomputable section
open NumberField IsDedekindDomain UnitDistance.NumberFieldAnalysis
open scoped Classical NumberField
namespace UnitDistance.BinaryTower.ProfileDirect.MarkStage
open Direct (B)
open DirectRelations (Support d)
open DirectRelations.Eleven (Γ Omega χ)

open DirectRelations.Eleven (Presentation LocalGal res)
open UnitDistance.MixedTower.Groups (Source sourceGen)
open ProCGroups.Presentations
open CoinFive.Cover
open GroupAugmentation
local notation "k" => ZMod 2

open UnitDistance.ArithmeticProP
open UnitDistance.Octic

variable (ℓ : Fin 2 → Set Γ) (P : Presentation)

def Unchanged : Prop :=
  ∀ j, ∀ x ∈ ℓ j, ∀ i : Fin 9, (χ x).toAdd (Fin.castAdd 2 i) = 0

def unitSign (i : Fin 9) : Γ →* Multiplicative k where
  toFun g := Multiplicative.ofAdd ((χ g).toAdd (Fin.castAdd 2 i))
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (q : Global ℓ →ₜ* G)

omit [DiscreteTopology G] in
theorem dual_of_level (hl : Unchanged ℓ) (hq : Function.Surjective q)
    (n : ℕ) (hk : q.toMonoidHom.ker = level (Global ℓ) (n+1)) :
    ∃ c : Fin 9 → SixGrowth.Character G, CoinFive.DualUnits c (nine ℓ P q) ∧
      ∀ i g, (c i).val (q (quotient ℓ g)) = (χ g).toAdd (Fin.castAdd 2 i) := by
  let r := (q.comp (quotient ℓ)).toMonoidHom
  have hr : Function.Surjective r := hq.comp (project_onto ℓ markedFrob)
  have hs (i : Fin 9) : r.ker ≤ (unitSign i).ker := by
    intro g hg
    have hm : quotient ℓ g ∈ q.toMonoidHom.ker := hg
    rw [hk] at hm
    exact congrArg Multiplicative.ofAdd (stage_keeps ℓ P n hl i g hm)
  let b (i : Fin 9) := MonoidHom.liftOfSurjective r hr ⟨unitSign i, hs i⟩
  let c : Fin 9 → SixGrowth.Character G := fun i =>
    ⟨fun x => (b i x).toAdd,fun x y => by rw [map_mul]; rfl⟩
  have he (i : Fin 9) (g : Γ) :
      (c i).val (q (quotient ℓ g)) = (χ g).toAdd (Fin.castAdd 2 i) := by
    change (b i (r g)).toAdd = (unitSign i g).toAdd
    exact congrArg Multiplicative.toAdd (MonoidHom.liftOfRightInverse_comp_apply r _ _ _ g)
  refine ⟨c,?_,he⟩
  intro i j
  change (c i).val (q (quotient ℓ (P.π (sourceGen (Fin.castAdd 2 j))))) = _
  rw [he,P.gen]
  change (Pi.single (Fin.castAdd 2 j) 1 : Fin 11 → k) (Fin.castAdd 2 i) = _
  by_cases hij : i = j
  · subst i
    rw [Pi.single_eq_same,ite_eq_left rfl]
  · rw [Pi.single_eq_of_ne (by intro h; apply hij; exact Fin.ext (congrArg (fun a : Fin 11 => a.val) h)),
      ite_eq_right hij]

attribute [local instance] finite galois number

abbrev StageGal (n : ℕ) := Gal(field (stageU ℓ P n)/B)

theorem stage_data (n : ℕ) (hl : Unchanged ℓ) (ha : Aligned ℓ P) :
    ∃ (q : Global ℓ →ₜ* StageGal ℓ P n) (c : Fin 9 → SixGrowth.Character (StageGal ℓ P n)),
      Function.Surjective q ∧ q.toMonoidHom.ker = level (Global ℓ) (n+1) ∧
      (∀ g, q (quotient ℓ g) = openNormalQuotientEquivFiniteGaloisField B Omega
        (stageU ℓ P n) (projection (stageU ℓ P n) g)) ∧
      Subgroup.closure (Set.range (nine ℓ P q)) = ⊤ ∧ CoinFive.DualUnits c (nine ℓ P q) ∧
      ∀ i g, (c i).val (q (quotient ℓ g)) = (χ g).toAdd (Fin.castAdd 2 i) := by
  obtain ⟨q,hq,hk,he⟩ := stage_q ℓ P n
  obtain ⟨c,hc,hv⟩ := dual_of_level ℓ P q hl hq n hk
  exact ⟨q,c,hq,hk,he,nine_span ℓ P q hq ha,hc,hv⟩

theorem arithmetic_of_rows (n : ℕ) (C : Lift) (hl : Unchanged ℓ) (ha : Aligned ℓ P)
    (hσ : ∀ x, quotient ℓ x = 1 → quotient ℓ (C.action x) = 1)
    (hd : ∀ j, Factors (quotient ℓ).toMonoidHom j)
    {m M : ℕ} (a : DirectGrowth.Rows (StageGal ℓ P n) m M) :
    Arithmetic (field (stageU ℓ P n)) m := by
  obtain ⟨q,_,_,_,_,hu,_⟩ := stage_data ℓ P n hl ha
  exact arithmetic _ (stage_conditions ℓ P n C hl hσ hd) hu a

end UnitDistance.BinaryTower.ProfileDirect.MarkStage
