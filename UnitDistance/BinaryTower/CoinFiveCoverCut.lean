module

public import UnitDistance.BinaryTower.CoinFiveCoverGlobal
public import UnitDistance.BinaryTower.CoinFiveCoverPull
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section

/-! The quotient by two local kernels and two marked squares. Global
conjugation need only preserve the local kernels and the marked
elements up to conjugacy. Each local homomorphism descends to its
chosen finite quotient. -/
namespace UnitDistance.BinaryTower.CoinFive.Cover
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

open GroupAugmentation ProCGroups.Presentations
set_option backward.isDefEq.respectTransparency false
local notation "k" => ZMod 2

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G]

theorem D_lc (f : Source →ₜ* G) (hg : IsPGroup 2 G) : IsLocallyConstant (D f) := by
  obtain ⟨ψ,_,he⟩ := D_finite f hg
  rw [funext he]
  intro S
  exact (isOpen_discrete {z :
    ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (FoxAffine k G (ι := Fin 11))) |
      pad z.left.toAdd ∈ S}).preimage ψ.continuous

theorem D_product [DiscreteTopology G] (f : Source →ₜ* G) (hg : IsPGroup 2 G)
    (x y : Source) : D f (x*y) = D f x + fun i => delta k (f x) * D f y i :=
  funext (D_mul f hg x y)

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (ℓ : Fin 2 → Set Γ) (y : Fin 2 → Γ)

def kernel : Subgroup Γ := closedNormalClosure (relations ℓ y)

instance kernel_normal : (kernel ℓ y).Normal := closedNormalClosure_normal _
instance kernel_closed : IsClosed (kernel ℓ y : Set Γ) := closedNormalClosure_isClosed _

abbrev Cut := Γ ⧸ kernel ℓ y

def project : Γ →ₜ* Cut ℓ y :=
  ⟨QuotientGroup.mk' _,QuotientGroup.continuous_mk⟩

theorem project_onto : Function.Surjective (project ℓ y) := QuotientGroup.mk'_surjective _

theorem project_ker : (project ℓ y).toMonoidHom.ker =
    closedNormalClosure (relations ℓ y) := QuotientGroup.ker_mk' _

theorem project_local (j : Fin 2) {x : Γ} (hx : x ∈ ℓ j) : project ℓ y x = 1 :=
  (QuotientGroup.eq_one_iff _).mpr
    (subset_closedNormalClosure (relations ℓ y) (Or.inl (Set.mem_iUnion.mpr ⟨j,hx⟩)))

theorem project_sq (j : Fin 2) : project ℓ y (y j)^2 = 1 := by
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr
    (subset_closedNormalClosure (relations ℓ y) (Or.inr ⟨j,rfl⟩))

variable {E : Type} [Group E] [TopologicalSpace E] [T2Space E]

theorem ker_le (g : Γ →ₜ* E) (hl : ∀ j, ∀ x ∈ ℓ j, g x = 1)
    (hy : ∀ j, g (y j)^2 = 1) : kernel ℓ y ≤ g.toMonoidHom.ker := by
  apply closedNormalClosure_le_closed_normal (isClosed_singleton.preimage g.continuous)
  intro x hx
  rcases hx with h|⟨j,rfl⟩
  · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
    exact hl j x hj
  exact (map_pow g (y j) 2).trans (hy j)

theorem descend (g : Γ →ₜ* E) (hl : ∀ j, ∀ x ∈ ℓ j, g x = 1)
    (hy : ∀ j, g (y j)^2 = 1) :
    ∃ t : Cut ℓ y →ₜ* E, ∀ x, t (project ℓ y x) = g x := by
  let t := QuotientGroup.lift _ g.toMonoidHom (ker_le ℓ y g hl hy)
  have hc : Continuous t := by
    apply (QuotientGroup.isQuotientMap_mk (kernel ℓ y)).continuous_iff.mpr
    exact g.continuous
  exact ⟨⟨t,hc⟩,fun _ => rfl⟩

theorem project_stability (σ : Γ →ₜ* Γ)
    (hl : ∀ j, ∀ x ∈ ℓ j, ∃ z ∈ ℓ j, IsConj z (σ x))
    (hy : ∀ j, IsConj (y j) (σ (y j))) :
    ∀ x, project ℓ y x = 1 → project ℓ y (σ x) = 1 := by
  have hc {a b : Γ} (ha : project ℓ y a = 1) (h : IsConj a b) :
      project ℓ y b = 1 := by
    obtain ⟨u,rfl⟩ := isConj_iff.mp h
    rw [map_mul,map_mul,map_inv,ha,mul_one,mul_inv_cancel]
  have h : kernel ℓ y ≤ ((project ℓ y).comp σ).toMonoidHom.ker := by
    apply ker_le
    · intro j x hx
      obtain ⟨z,hz,he⟩ := hl j x hx
      exact hc (project_local ℓ y j hz) he
    intro j
    change project ℓ y (σ (y j)) ^ 2 = 1
    rw [← map_pow]
    exact hc ((map_pow _ _ _).trans (project_sq ℓ y j)) ((hy j).pow 2)
  exact fun x hx => h ((QuotientGroup.eq_one_iff _).mp hx)

theorem project_stable_equiv (σ : Γ ≃ₜ* Γ)
    (hl : ∀ j, ∀ x ∈ ℓ j, ∃ z ∈ ℓ j, IsConj z (σ x))
    (hy : ∀ j, IsConj (y j) (σ (y j))) :
    ∀ x, project ℓ y x = 1 → project ℓ y (σ x) = 1 :=
  project_stability ℓ y ⟨σ.toMulEquiv.toMonoidHom,σ.continuous⟩ hl hy

omit [T2Space E] in
theorem local_factor [DiscreteTopology E] {U : Type} [Group U]
    (j : Fin 2) (a : U →* Γ) (e : U →* E) (he : Function.Surjective e)
    (hl : a '' (e.ker : Set U) ⊆ ℓ j) :
    ∃ t : E →ₜ* Cut ℓ y, ∀ x, t (e x) = project ℓ y (a x) := by
  let g := (project ℓ y).toMonoidHom.comp a
  have hk : e.ker ≤ g.ker :=
    fun x hx => project_local ℓ y j (hl ⟨x,hx,rfl⟩)
  let t := e.liftOfSurjective he ⟨g,hk⟩
  exact ⟨⟨t,continuous_of_discreteTopology⟩,
    fun x => MonoidHom.liftOfRightInverse_comp_apply e _ _ _ x⟩

end
end UnitDistance.BinaryTower.CoinFive.Cover
