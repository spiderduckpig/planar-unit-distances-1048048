module

public import UnitDistance.BinaryTower.CoinFiveCoverFox
public import UnitDistance.FiniteFreeProTwo
public import UnitDistance.ProTwoFiniteQuotient

@[expose] public section

/-! Finite quotients of any continuous image of the free pro-two group.
One extra iteration ensures that every elementary quotient is retained,
including at depth zero. -/
namespace UnitDistance.BinaryTower.CoinFive.Cover
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

open GroupAugmentation
open FiniteFreeProTwo (Carrier generator isFree)
set_option backward.isDefEq.respectTransparency false
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  {d : ℕ}

abbrev Stage (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (n : ℕ) :=
  H ⧸ level H (n+1)

def proj (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (n : ℕ) : H →ₜ* Stage H n :=
  ⟨QuotientGroup.mk' _,QuotientGroup.continuous_mk⟩

theorem onto (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (n : ℕ) : Function.Surjective (proj H n) :=
  QuotientGroup.mk'_surjective _

theorem ker_proj (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (n : ℕ) : (proj H n).toMonoidHom.ker = level H (n+1) :=
  QuotientGroup.ker_mk' _

omit [T2Space H] [IsTopologicalGroup H] in
theorem dense_source (p : Carrier d →ₜ* H) (hp : Function.Surjective p) :
    DenseRange (p.toMonoidHom.comp (FreeGroup.lift (generator d))) := by
  have hd : DenseRange (FreeGroup.lift (generator d)) := by
    rw [DenseRange, dense_iff_closure_eq,← MonoidHom.coe_range,
      FreeGroup.range_lift_eq_closure,← Subgroup.topologicalClosure_coe,
      (isFree d).generates_range,Subgroup.coe_top]
  exact hp.denseRange.comp hd p.continuous

omit [T2Space H] in
theorem finite_stage (p : Carrier d →ₜ* H) (hp : Function.Surjective p) (n : ℕ) :
    Finite (Stage H n) := finite _ (dense_source p hp) (n+1)

omit [T2Space H] in
theorem open_level (p : Carrier d →ₜ* H) (hp : Function.Surjective p) (n : ℕ) :
    IsOpen (level H n : Set H) := isOpen _ (dense_source p hp) n

omit [T2Space H] in
theorem two_stage (p : Carrier d →ₜ* H) (hp : Function.Surjective p) (n : ℕ) :
    IsPGroup 2 (Stage H n) := by
  have hf := finite_stage p hp n
  have hd : DiscreteTopology (Stage H n) := inferInstance
  exact isPGroup_of_freeProTwo_surjective _ (isFree d) ((proj H n).comp p)
    ((onto H n).comp hp)

omit [T2Space H] in
theorem project_stable (σ : H →ₜ* H) (n : ℕ) {x : H} (hx : proj H n x = 1) :
    proj H n (σ x) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (level_map σ ((QuotientGroup.eq_one_iff _).mp hx))

omit [T2Space H] in
def retain_map {E : Type} [Group E] [TopologicalSpace E] [T2Space E]
    (f : H →ₜ* E) (he : ∀ x, f x^2 = 1) (n : ℕ) : Stage H n →* E :=
  QuotientGroup.lift _ f.toMonoidHom (retain f he n)

omit [T2Space H] in
@[simp] theorem retain_proj {E : Type} [Group E] [TopologicalSpace E] [T2Space E]
    (f : H →ₜ* E) (he : ∀ x, f x^2 = 1) (n : ℕ) (x : H) :
    retain_map f he n (proj H n x) = f x := rfl

end
end UnitDistance.BinaryTower.CoinFive.Cover
