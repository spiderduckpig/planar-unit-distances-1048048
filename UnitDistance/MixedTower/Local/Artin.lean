module

public import UnitDistance.Upstream.Yamaguchi.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.Main
public import UnitDistance.Upstream.Yamaguchi.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.FiniteExtensionCompleteDVF
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.GroupTheory.PGroup

@[expose] public section

/-!
# Absolute lifts of the four dyadic letters

The Artin condition is imposed simultaneously in every finite Galois
extension. In particular it can be specialized to each quadratic field
used to read the global elementary quotient.
-/

noncomputable section

namespace UnitDistance.MixedTower.Local

open scoped ValuativeRel
open LocalFieldTheory LocalClassFieldTheory

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

def HasArtin (σ : Gal(AlgebraicClosure K/K)) (u : Kˣ) : Prop :=
  ∀ (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] [IsGalois K E],
    Abelianization.of (AlgEquiv.restrictNormalHom E σ) = localArtinMonoidHom K E u

variable [CharZero K]

structure Dyadic (π : K) : Prop where
  uniformizer : (localCompleteDVF K).valuation.IsUniformizer π
  two : (localCompleteDVF K).valuation 2 = (localCompleteDVF K).valuation π ^ 2
  card : Nat.card (localCompleteDVF K).residueField = 2

variable {K} {π : K} (D : Dyadic K π)

namespace Dyadic

include D in
theorem unit_ne (n : ℕ) (hn : n ≠ 0) : 1 + π ^ n ≠ 0 := by
  let v := (localCompleteDVF K).valuation
  have hv : v (π^n) < 1 := by
    rw [map_pow]
    exact pow_lt_one₀ zero_le D.uniformizer.val_lt_one hn
  intro he
  have hh := v.map_one_add_of_lt hv
  rw [he, map_zero] at hh
  exact zero_ne_one hh

def ua : Kˣ := Units.mk0 (1+π) (by simpa using D.unit_ne 1 (by decide))
def ub : Kˣ := Units.mk0 (1+π^3) (D.unit_ne 3 (by decide))
def uc (_ : Dyadic K π) : Kˣ := Units.mk0 5 (by norm_num)
def uf : Kˣ := Units.mk0 π D.uniformizer.ne_zero

@[simp] theorem coe_ua : (D.ua : K) = 1+π := rfl
@[simp] theorem coe_ub : (D.ub : K) = 1+π^3 := rfl
@[simp] theorem coe_uc : (D.uc : K) = 5 := rfl
@[simp] theorem coe_uf : (D.uf : K) = π := rfl

end Dyadic

structure Lifts (D : Dyadic K π) where
  a : Gal(AlgebraicClosure K/K)
  b : Gal(AlgebraicClosure K/K)
  c : Gal(AlgebraicClosure K/K)
  f : Gal(AlgebraicClosure K/K)
  ha : HasArtin K a D.ua
  hb : HasArtin K b D.ub
  hc : HasArtin K c D.uc
  hf : HasArtin K f D.uf

def Lifts.Generates {D : Dyadic K π} (s : Lifts D) : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
    (ρ : Gal(AlgebraicClosure K/K) →ₜ* G), IsPGroup 2 G → Function.Surjective ρ →
      Subgroup.closure ({ρ s.a, ρ s.b, ρ s.c, ρ s.f} : Set G) = ⊤

end UnitDistance.MixedTower.Local

