module

public import UnitDistance.BinaryTower.CoinFiveCoverDerivative

@[expose] public section

/-! It suffices to control the free presentation kernel and one lift
of each actual global relation. Normal generation then gives every row
on the larger kernel. -/
namespace UnitDistance.BinaryTower.CoinFive.Cover
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

open GroupAugmentation
open ProCGroups.Presentations
open SixGrowth (V W row boundary)
set_option backward.isDefEq.respectTransparency false
local notation "k" => ZMod 2

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]

def good (f : Source →ₜ* G) (hg : IsPGroup 2 G) (T : Submodule k (V G)) :
    Subgroup Source where
  carrier := {x | f x = 1 ∧ D f x ∈ T}
  one_mem' := by simp [D_one f hg]
  mul_mem' {x y} hx hy := by
    have he : D f (x*y) = D f x + D f y := by
      funext i
      simp [D_mul f hg,hx.1]
    exact ⟨by rw [map_mul,hx.1,hy.1,mul_one],he.symm ▸ T.add_mem hx.2 hy.2⟩
  inv_mem' {x} hx := by
    have he : D f x⁻¹ = -(D f x) := by
      funext i
      simp [D_inv f hg,hx.1]
    exact ⟨by rw [map_inv,hx.1,inv_one],he.symm ▸ T.neg_mem hx.2⟩

theorem good_normal (f : Source →ₜ* G) (hg : IsPGroup 2 G)
    {T : Submodule k (V G)} (ht : Stable T) : (good f hg T).Normal where
  conj_mem x hx y := by
    refine ⟨by rw [map_mul,map_mul,map_inv,hx.1,mul_one,mul_inv_cancel],?_⟩
    rw [D_conj f hg _ _ hx.1]
    exact ht _ hx.2 _

theorem good_closed (f : Source →ₜ* G) (hg : IsPGroup 2 G)
    (T : Submodule k (V G)) : IsClosed (good f hg T : Set Source) :=
  (isClosed_singleton.preimage f.continuous).inter (D_closed f hg T)

variable {Γ H : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]

omit [IsTopologicalGroup H] [T2Space H] in
theorem normal_rows (π : Source →ₜ* Γ) (hπ : Function.Surjective π)
    (P : Γ →ₜ* H) (R : Set Γ) (hR : P.toMonoidHom.ker = closedNormalClosure R)
    (q : H →ₜ* G) (hg : IsPGroup 2 G)
    (T : Submodule k (V G)) (ht : Stable T)
    (hker : ∀ x, π x = 1 → D (q.comp (P.comp π)) x ∈ T)
    (hl : ∀ y ∈ R, ∃ x, π x = y ∧ D (q.comp (P.comp π)) x ∈ T)
    (x : Source) (hx : P (π x) = 1) : D (q.comp (P.comp π)) x ∈ T := by
  let f := q.comp (P.comp π)
  let N := good f hg T
  have hN : N.Normal := good_normal f hg ht
  have h₁ : π.toMonoidHom.ker ≤ N := by
    intro z hz
    have he : π z = 1 := hz
    exact ⟨by change q (P (π z)) = 1; rw [he,map_one,map_one],hker z he⟩
  have h₂ : P.toMonoidHom.ker ≤ N.map π.toMonoidHom := by
    have hn : (N.map π.toMonoidHom).Normal := Subgroup.Normal.map hN π.toMonoidHom hπ
    have hc : IsClosed (N.map π.toMonoidHom : Set Γ) :=
      ((good_closed f hg T).isCompact.image π.continuous).isClosed
    rw [hR]
    apply closedNormalClosure_le_closed_normal hc
    intro y hy
    obtain ⟨r,rfl,hr⟩ := hl y hy
    have he : P (π r) = 1 := by
      change π r ∈ P.toMonoidHom.ker
      rw [hR]
      exact subset_closedNormalClosure _ hy
    exact ⟨r,⟨by change q (P (π r)) = 1; rw [he,map_one],hr⟩,rfl⟩
  have hu : x ∈ (N.map π.toMonoidHom).comap π.toMonoidHom := h₂ hx
  rw [Subgroup.comap_map_eq,sup_of_le_left h₁] at hu
  exact hu.2

section
variable [IsTopologicalGroup G]

theorem cover_ker (p : Source →ₜ* H) (hp : Function.Surjective p)
    (q : H →ₜ* G) (hq : Function.Surjective q) {n : ℕ}
    (hn : q.toMonoidHom.ker ≤ level H n)
    (T : Submodule k (V G)) (ht : Stable T) (hd : dummy G 11 ∈ T)
    (hr : ∀ x, p x = 1 → D (q.comp p) x ∈ T) :
    LinearMap.ker (boundary (append (letters p q))) ≤ T ⊔ W G n := by
  have hg := isPGroup_of_freeProTwo_surjective _ (FiniteFreeProTwo.isFree 11)
    (q.comp p) (hq.comp hp)
  apply pad_cover ht hd
  apply cover (p.comp evaluate) (hp.comp eval_surj) q.toMonoidHom hn _
    (span_letters p hp q hq) _ _
  · intro r h
    have hh := hr (evaluate r) h
    rw [D_completed _ hg] at hh
    exact hh
  intro w
  rw [lift_letters]
  change q (p (completionMap gen (wordCompletion _ w))) = q (p _)
  rw [completionMap_word]
end

end
end UnitDistance.BinaryTower.CoinFive.Cover
