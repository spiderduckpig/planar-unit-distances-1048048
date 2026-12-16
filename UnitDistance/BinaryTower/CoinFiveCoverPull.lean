module

public import UnitDistance.BinaryTower.CoinFiveCoverStage

@[expose] public section

/-! Pulling the finite stage back along a compact quotient preserves
stability, the original relations, and every elementary observation.
Any realization with this kernel gives the homomorphism used by cover. -/
namespace UnitDistance.BinaryTower.CoinFive.Cover
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

open FiniteFreeProTwo (Carrier)
set_option backward.isDefEq.respectTransparency false

variable {Γ H E : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Group E] [TopologicalSpace E] {d : ℕ}

def pullback (P : Γ →ₜ* H) (n : ℕ) : Subgroup Γ :=
  (level H (n+1)).comap P.toMonoidHom

omit [IsTopologicalGroup Γ] in
instance pullback_normal (P : Γ →ₜ* H) (n : ℕ) : (pullback P n).Normal :=
  (level_normal _ _).comap P.toMonoidHom

omit [IsTopologicalGroup Γ] in
theorem pullback_open (P : Γ →ₜ* H) (p : Carrier d →ₜ* H)
    (hp : Function.Surjective p) (n : ℕ) : IsOpen (pullback P n : Set Γ) :=
  (open_level p hp (n+1)).preimage P.continuous

omit [IsTopologicalGroup Γ] in
theorem ker_le_pullback (P : Γ →ₜ* H) (n : ℕ) :
    P.toMonoidHom.ker ≤ pullback P n := by
  intro x hx
  change P x ∈ level H (n+1)
  rw [show P x = 1 from hx]
  exact Subgroup.one_mem _

variable [CompactSpace Γ] [T2Space H]

theorem pullback_le (P : Γ →ₜ* H) (hP : Function.Surjective P)
    [T2Space E] (f : Γ →ₜ* E) (he : ∀ x, f x^2 = 1)
    (hk : P.toMonoidHom.ker ≤ f.toMonoidHom.ker) (n : ℕ) :
    pullback P n ≤ f.toMonoidHom.ker := by
  intro x hx
  obtain ⟨y,hy,hy'⟩ := level_lift P hP (show P x ∈ level H (n+1) from hx)
  have hz : f (x*y⁻¹) = 1 :=
    hk (show P (x*y⁻¹) = 1 by rw [map_mul,map_inv,hy',mul_inv_cancel])
  rwa [map_mul,map_inv,show f y = 1 from retain f he n hy,inv_one,mul_one] at hz

theorem pullback_stable (P : Γ →ₜ* H) (hP : Function.Surjective P)
    (σ : Γ →ₜ* Γ) (hσ : ∀ x, P x = 1 → P (σ x) = 1) (n : ℕ)
    {x : Γ} (hx : x ∈ pullback P n) : σ x ∈ pullback P n := by
  obtain ⟨y,hy,hy'⟩ := level_lift P hP (show P x ∈ level H (n+1) from hx)
  have hz := hσ (x*y⁻¹) (by rw [map_mul,map_inv,hy',mul_inv_cancel])
  rw [map_mul,map_inv,map_mul,map_inv,mul_inv_eq_one] at hz
  change P (σ x) ∈ level H (n+1)
  rw [hz]
  exact level_map P (level_map σ hy)

omit [IsTopologicalGroup Γ] in
theorem realize (P : Γ →ₜ* H) (hP : Function.Surjective P)
    (g : Γ →ₜ* E) (hg : Function.Surjective g) {n : ℕ}
    (hk : g.toMonoidHom.ker = pullback P n) :
    ∃ q : H →ₜ* E, Function.Surjective q ∧ q.toMonoidHom.ker = level H (n+1) ∧
      ∀ x, q (P x) = g x := by
  have hi : P.toMonoidHom.ker ≤ g.toMonoidHom.ker := hk.symm ▸ ker_le_pullback P n
  let q := P.toMonoidHom.liftOfSurjective hP ⟨g.toMonoidHom,hi⟩
  have he (x : Γ) : q (P x) = g x :=
    MonoidHom.liftOfRightInverse_comp_apply P.toMonoidHom _ _ _ _
  have hc : Continuous q := by
    apply (P.continuous.isClosedMap.isQuotientMap P.continuous hP).continuous_iff.mpr
    change Continuous (q ∘ P)
    rw [show q ∘ P = g from funext he]
    exact g.continuous
  refine ⟨⟨q,hc⟩,?_,?_,he⟩
  · intro z
    obtain ⟨x,rfl⟩ := hg z
    exact ⟨P x,he x⟩
  ext y
  obtain ⟨x,rfl⟩ := hP y
  change q (P x) = 1 ↔ P x ∈ level H (n+1)
  rw [he]
  exact SetLike.ext_iff.mp hk x

end
end UnitDistance.BinaryTower.CoinFive.Cover
