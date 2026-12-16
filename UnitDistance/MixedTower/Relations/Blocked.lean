module

public import UnitDistance.MixedTower.Relations.Heisenberg
public import UnitDistance.MixedTower.Relations.Obstruction
public import UnitDistance.MixedTower.Relations.Root

@[expose] public section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

/-!
# Non-splitting at the marked place

A lift to the triangular group would give a character contradicting
quadratic norm symmetry. Only the values at the chosen letters are
required.
-/

noncomputable section
namespace UnitDistance.MixedTower.Relations
open scoped ValuativeRel
open LocalFieldTheory Groups ClassTwo

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CharZero K]

theorem blocked {u : Kˣ} {r : AlgebraicClosure K}
    (hr : r^2 = algebraMap K _ (u : K))
    (j : Place) (x : Len j → Gal(AlgebraicClosure K/K)) (h : Generates x)
    (ha : Local.HasArtin K (x (mark j)) u)
    (hx : ∀ k, x k r = r ↔ k ≠ last j) : BlocksLift j x := by
  intro π hπ
  have hr0 : r ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : 2 ≠ 0)] at hr
    exact u.ne_zero ((algebraMap K _).injective (hr.symm.trans (map_zero _).symm))
  obtain ⟨η,hη⟩ := root_char hr hr0
  let a : H j →ₜ* Multiplicative F :=
    { toFun := fun g => Multiplicative.ofAdd (left j g.base)
      map_one' := by simp
      map_mul' := by intro g l; rw [GroupModel.mul_base,map_add]; rfl
      continuous_toFun := continuous_of_discreteTopology }
  have hp : IsPGroup 2 (Multiplicative F) := by
    apply IsPGroup.of_card (n := 1)
    change Nat.card (ZMod 2) = _
    rw [Nat.card_zmod,pow_one]
  have he : a.comp π = η := by
    apply h.ext hp
    intro k
    apply Multiplicative.toAdd.injective
    change left j (π (x k)).base = (η (x k)).toAdd
    rw [hπ k,at_left]
    split
    next eq =>
      have hn : (η (x k)).toAdd ≠ 0 := fun h0 => (hx k).mp ((hη _).mp h0) eq
      exact (by decide +kernel : ∀ y : ZMod 2, y ≠ 0 → 1 = y) _ hn
    next ne => exact ((hη _).mpr ((hx k).mpr ne)).symm
  have hf (g : Gal(AlgebraicClosure K/K)) (hg : g r = r) :
      left j (π g).base = 0 := by
    change ((a.comp π) g).toAdd = _
    rw [he]
    exact (hη _).mpr hg
  let τ := x (last j)
  let σ := x (mark j)
  let γ := τ⁻¹ * (σ * τ)
  have hσ : σ r = r := (hx _).mpr (different j)
  have hτ : τ r = -r := by
    have hs : (τ r)^2 = r^2 := by rw [← map_pow,hr,τ.commutes]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_left (fun e => (hx _).mp e rfl)
  have hc : Continuous (fun g => (π g).central) :=
    (continuous_of_discreteTopology (f := fun y : H j => y.central)).comp π.continuous
  have hz : (π σ).central = (π γ).central :=
    artin_conjugate hr τ σ hτ hσ ha _ hc (by
      intro g l hg _
      rw [map_mul,GroupModel.mul_central,law_apply,hf g hg,zero_mul,add_zero])
  have heq : σ * τ = τ * γ := (mul_inv_cancel_left τ (σ * τ)).symm
  have h1 := congrArg (fun g => (π g).base) heq
  have h2 := congrArg (fun g => (π g).central) heq
  simp only [map_mul,GroupModel.mul_base,GroupModel.mul_central,law_apply] at h1 h2
  have hb : (π γ).base = (π σ).base := by
    rw [add_comm] at h1
    exact (add_left_cancel h1).symm
  have ht : left j (π τ).base = 1 := by rw [hπ,at_left,ite_eq_left rfl]
  have hs : right j (π σ).base = 1 := by rw [hπ,at_right]
  rw [hf σ hσ,zero_mul,add_zero,ht,hb,hs,one_mul,hz,add_comm] at h2
  exact one_ne_zero ((left_eq_add.mp h2))

end UnitDistance.MixedTower.Relations
