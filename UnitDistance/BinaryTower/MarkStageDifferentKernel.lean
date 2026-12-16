module

public import UnitDistance.BinaryTower.MarkStageThrough
public import UnitDistance.BinaryTower.DirectWildDifferent
public import UnitDistance.BinaryTower.MarkStageDifferent

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

/-! Identify the completed fields at every prime, then use a common
kernel comparison for the marked primes and for the dyads. -/

noncomputable section
open NumberField IsDedekindDomain UnitDistance.NumberFieldAnalysis
open scoped Classical NumberField
namespace UnitDistance.BinaryTower.ProfileDirect.MarkStage
open Direct (B)
open DirectRelations (Support d)
open DirectRelations.Eleven (Γ Omega χ)

open UnitDistance.MixedTower UnitDistance.MixedTower.Layers
open ClassFieldTower.Martinet.Shafarevich

attribute [local instance] finite galois number Adjoined.valuation Adjoined.nonarch
  Adjoined.fin Adjoined.gal

variable (U : OpenNormalSubgroup Γ)

abbrev realize : field U →ₐ[B] AlgebraicClosure B := Omega.val.comp (field U).val

theorem ef_le_two (v : HeightOneSpectrum (𝓞 B)) (hv : v ∉ Support)
    (hs : (projection U (frob v hv)) ^ 2 = 1) (P : PrimeFiber B (field U) v) :
    P.1.asIdeal.ramificationIdx (𝓞 B) * P.1.asIdeal.inertiaDeg (𝓞 B) ≤ 2 := by
  let : IsGalois (v.adicCompletion B) (localField v (field U).val) :=
    Adjoined.galois v (realize U)
  let w : Above (field U) v := chosenFinitePlaceExtension v
  have he := (Adjoined.orders v (realize U) w).1.symm.trans (Localization.ef v w P)
  exact he.symm.le.trans (adic_bound v U hv hs)

variable {K : Type} [Field K] [NumberField K] [Algebra B K] [IsGalois B K]
    {H : Type} [Group H]

open ProfileSix.Ramification (order)
open Ramification (denominator exponents)

/-- The last allowed upper break at the prime of norm 256 or 1024. -/
def cap (i : Fin 2) : ℝ := (exponents i : ℝ) / denominator - 1

theorem cap_values (i : Fin 2) :
    cap i = (![3482793 / 2097151, 108713 / 65535] : Fin 2 → ℝ) i + 1 / 100000000 := by
  fin_cases i <;> norm_num [cap, exponents, denominator]

theorem cap_nonneg (i : Fin 2) : 0 ≤ cap i := by
  rw [cap_values]
  fin_cases i <;> norm_num

def Factors (ρ : Γ →* H) (i : Fin 2) : Prop :=
  Through (DirectRelations.dyads i) ρ (cap i)

theorem Factors.map {ρ : Γ →* H} {i : Fin 2} (h : Factors ρ i)
    {G : Type} [Group G] (f : H →* G) : Factors (f.comp ρ) i :=
  Through.map (DirectRelations.dyads i) h f

theorem cut_of_factors (j : K →ₐ[B] Omega) (ρ : Γ →* H)
    (hρ : ∀ g, ρ g = 1 ↔ ∀ x : K, g (j x) = j x)
    (i : Fin 2) (h : Factors ρ i) :
    Cut (DirectRelations.dyads i) (Omega.val.comp j) (cap i) := by
  let v := DirectRelations.dyads i
  let : FiniteDimensional (v.adicCompletion B) (localField v j) :=
    Adjoined.finite v (Omega.val.comp j)
  let : IsGalois (v.adicCompletion B) (localField v j) :=
    Adjoined.galois v (Omega.val.comp j)
  exact through_bound v j ρ hρ h

theorem different_of_factors (j : K →ₐ[B] Omega) (ρ : Γ →* H)
    (hρ : ∀ g, ρ g = 1 ↔ ∀ x : K, g (j x) = j x)
    (h : ∀ i, Factors ρ i) : Ramification.Control K DirectRelations.dyads := by
  let d := DirectRelations.dyads
  refine on_support d (outside_of_embedding j) (fun i P => denominator * order P
    (differentIdeal (𝓞 B) (𝓞 K)) ≤ exponents i * P.ramificationIdx (𝓞 B)) ?_
  intro i Q
  let w : Above K (d i) := chosenFinitePlaceExtension (d i)
  exact at_place (d i) w (a := exponents i) (b := denominator) (by decide) (cap_nonneg i)
    (Cut.completed (d i) w (Omega.val.comp j) (cut_of_factors j ρ hρ i (h i))) Q

end UnitDistance.BinaryTower.ProfileDirect.MarkStage
