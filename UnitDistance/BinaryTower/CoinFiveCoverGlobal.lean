module

public import UnitDistance.BinaryTower.CoinFiveCoverKernel

@[expose] public section

/-! Global coverage with two local kernels and two marked Frobenius
squares. The marked rows are constructed on the free pro-two source
and automatically have positive degree and the required annihilator. -/
namespace UnitDistance.BinaryTower.CoinFive.Cover
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

open GroupAugmentation
open ProCGroups.Presentations
open SixGrowth (V W row boundary positive)
set_option backward.isDefEq.respectTransparency false
local notation "k" => ZMod 2
variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]

def marks (f : Source →ₜ* G) (u : Fin 2 → Source) (j : Fin 2) : V G :=
  D f ((u j)^2)

theorem D_sq (f : Source →ₜ* G) (hg : IsPGroup 2 G) (x : Source) (i : Fin 12) :
    D f (x^2) i = (delta k (f x)-1)*D f x i := by
  have hn (z : A k G) : -z = z := by
    rw [← neg_one_smul k z,CharTwo.neg_eq,one_smul]
  rw [sq,D_mul f hg,sub_mul,one_mul,sub_eq_add_neg,hn,add_comm]

theorem marks_mem (f : Source →ₜ* G) (hg : IsPGroup 2 G) (u : Fin 2 → Source) (j : Fin 2) :
    marks f u j ∈ W G 1 := by
  intro i _
  change D f ((u j)^2) i ∈ power k G 1
  rw [D_sq f hg]
  exact mul_mem_right k G _ _ _ (by simp [power_one])

theorem marks_positive (f : Source →ₜ* G) (hg : IsPGroup 2 G) (u : Fin 2 → Source) (j : Fin 2) :
    positive (marks f u j) := by
  intro i
  have h := marks_mem f hg u j i trivial
  change _ ∈ power k G 1 at h
  rw [power_one] at h
  exact h

theorem D_sq_killed (f : Source →ₜ* G) (hg : IsPGroup 2 G) (x : Source)
    (hx : f x ^ 2 = 1) (i : Fin 12) :
    (delta k (f x)-1) * D f (x^2) i = 0 := by
  rw [sq] at hx
  rw [sq,D_mul f hg,sub_mul,mul_add,← mul_assoc,delta_mul,hx,delta_one,one_mul,
    one_mul,add_comm,sub_self]

variable {Γ H : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]

def relations (ℓ : Fin 2 → Set Γ) (y : Fin 2 → Γ) : Set Γ :=
  (⋃ j, ℓ j) ∪ Set.range (fun j => y j ^ 2)

omit [IsTopologicalGroup H] [T2Space H] [T2Space Γ] in
theorem marks_killed (π : Source →ₜ* Γ) (P : Γ →ₜ* H) (q : H →ₜ* G)
    (hg : IsPGroup 2 G) {ℓ : Fin 2 → Set Γ} {y : Fin 2 → Γ}
    (hR : P.toMonoidHom.ker = closedNormalClosure (relations ℓ y))
    (u : Fin 2 → Source) (hu : ∀ j, π (u j) = y j) (j : Fin 2) (i : Fin 12) :
    (delta k (q (P (y j)))-1) * marks (q.comp (P.comp π)) u j i = 0 := by
  have he : P (y j ^ 2) = 1 := by
    change y j ^ 2 ∈ P.toMonoidHom.ker
    rw [hR]
    exact subset_closedNormalClosure _ (Or.inr ⟨j,rfl⟩)
  rw [← hu j]
  refine D_sq_killed (q.comp (P.comp π)) hg (u j) ?_ i
  change q (P (π (u j))) ^ 2 = 1
  rw [hu,← map_pow,← map_pow,he,map_one]

def total (a b : Submodule k (V G)) (v : Fin 2 → V G) (n : ℕ) : Submodule k (V G) :=
  (a ⊔ b) ⊔ (⨆ j, LinearMap.range (row (v j))) ⊔ W G n

theorem global_cover [IsTopologicalGroup G]
    (π : Source →ₜ* Γ) (hπ : Function.Surjective π)
    (P : Γ →ₜ* H) (hP : Function.Surjective P)
    (q : H →ₜ* G) (hq : Function.Surjective q) {n : ℕ}
    (hn : q.toMonoidHom.ker ≤ level H n)
    {ℓ : Fin 2 → Set Γ} {y : Fin 2 → Γ}
    (hR : P.toMonoidHom.ker = closedNormalClosure (relations ℓ y))
    (u : Fin 2 → Source) (hu : ∀ j, π (u j) = y j)
    (a b : Submodule k (V G))
    (ha : ∀ x ∈ a, LinearMap.range (row x) ≤ a)
    (hb : ∀ x ∈ b, LinearMap.range (row x) ≤ b)
    (hd : dummy G 11 ∈ a)
    (hker : ∀ x, π x = 1 →
      D (q.comp (P.comp π)) x ∈ total a b (marks (q.comp (P.comp π)) u) n)
    (hl : ∀ j, ∀ g ∈ ℓ j, ∃ x, π x = g ∧
      D (q.comp (P.comp π)) x ∈ total a b (marks (q.comp (P.comp π)) u) n) :
    LinearMap.ker (boundary (append (letters (P.comp π) q))) ≤
      total a b (marks (q.comp (P.comp π)) u) n := by
  let f := q.comp (P.comp π)
  have hg := isPGroup_of_freeProTwo_surjective _ (FiniteFreeProTwo.isFree 11)
    f (hq.comp (hP.comp hπ))
  let T := total a b (marks f u) n
  have ht : Stable T := (((stable_of_range ha).sup (stable_of_range hb)).sup
    (Stable.iSup fun j => stable_row (marks f u j))).sup (stable_W n)
  have hd' : dummy G 11 ∈ T :=
    Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left hd))
  have hh (g : Γ) (h : g ∈ relations ℓ y) : ∃ x, π x = g ∧ D f x ∈ T := by
    rcases h with h|⟨j,rfl⟩
    · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
      exact hl j g hj
    refine ⟨(u j)^2,by rw [map_pow,hu],Submodule.mem_sup_left (Submodule.mem_sup_right ?_)⟩
    apply Submodule.mem_iSup_of_mem j
    exact ⟨1,by funext i; exact one_mul _⟩
  have hs (x) (hx : (P.comp π) x = 1) : D f x ∈ T :=
    normal_rows π hπ P _ hR q hg T ht hker hh x hx
  exact (cover_ker (P.comp π) (hP.comp hπ) q hq hn T ht hd' hs).trans
    (sup_le le_rfl le_sup_right)

end
end UnitDistance.BinaryTower.CoinFive.Cover
