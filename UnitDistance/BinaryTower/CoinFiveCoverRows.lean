module

public import UnitDistance.BinaryTower.CoinFiveCoverPad
public import UnitDistance.BinaryTower.GroupPrice

@[expose] public section

/-! Stability rules for row spaces and the two marked columns. It suffices
to know the images of the actual defining relations modulo the target
depth, uniformly over all finite realizations. -/
namespace UnitDistance.BinaryTower.CoinFive.Cover
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

open GroupAugmentation
open FiniteFreeProTwo (Carrier generator)
open ProCGroups.Presentations
open SixGrowth (V W row boundary)
local notation "k" => ZMod 2
variable {G : Type} [Group G] {ι : Type}

theorem Stable.sup {U V : Submodule k (ι → A k G)} (hu : Stable U) (hv : Stable V) :
    Stable (U ⊔ V) := by
  intro x hx a
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  exact Submodule.mem_sup.mpr ⟨_,hu _ hy a,_,hv _ hz a,funext fun i => (mul_add a (y i) (z i)).symm⟩

theorem Stable.iSup {J : Type} {U : J → Submodule k (ι → A k G)}
    (hu : ∀ j, Stable (U j)) : Stable (⨆ j, U j) := by
  intro x hx a
  refine Submodule.iSup_induction U (motive := fun y => (fun i => a*y i) ∈ ⨆ j, U j)
    hx (fun j y hy => Submodule.mem_iSup_of_mem j (hu j y hy a)) (by simp; exact Submodule.zero_mem _) ?_
  · intro y z hy hz
    have he : (fun i => a*(y+z) i) = (fun i => a*y i) + (fun i => a*z i) := by
      funext i
      exact mul_add _ _ _
    rw [he]
    exact Submodule.add_mem _ hy hz

theorem stable_W (n : ℕ) : Stable (W G n) :=
  fun x hx a i h => mul_mem_left k G n a (x i) (hx i h)

theorem stable_row (v : V G) : Stable (LinearMap.range (row v)) := by
  rintro _ ⟨a,rfl⟩ b
  exact ⟨b*a,funext fun i => mul_assoc b a (v i)⟩

theorem stable_of_range {L : Submodule k (V G)}
    (h : ∀ x ∈ L, LinearMap.range (row x) ≤ L) : Stable L :=
  fun x hx a => h x hx ⟨a,rfl⟩

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [Fintype G] [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology G]

theorem boundary_cover_mod (p : Carrier 11 →ₜ* H) (hp : Function.Surjective p)
    (R : Set (CompletedWords (Fin 11)))
    (hR : p.toMonoidHom.ker = closedNormalClosure (completionMap (generator 11) '' R))
    (q : H →ₜ* G) (hq : Function.Surjective q) {n : ℕ}
    (hn : q.toMonoidHom.ker ≤ level H n)
    (T : Submodule k (V G)) (ht : Stable T) (hd : dummy G 11 ∈ T)
    (hr : ∀ r ∈ R, pad (completedFoxDerivative G (letters p q) r) ∈ T ⊔ W G n) :
    LinearMap.ker (boundary (append (letters p q))) ≤ T ⊔ W G n :=
  (boundary_cover p hp R hR q hq hn _ (ht.sup (stable_W n)) (Submodule.mem_sup_left hd) hr).trans
    (sup_le le_rfl le_sup_right)

theorem cover_rows (p : Carrier 11 →ₜ* H) (hp : Function.Surjective p)
    (R : Set (CompletedWords (Fin 11)))
    (hR : p.toMonoidHom.ker = closedNormalClosure (completionMap (generator 11) '' R))
    (q : H →ₜ* G) (hq : Function.Surjective q) {n : ℕ}
    (hn : q.toMonoidHom.ker ≤ level H n)
    (a b : Submodule k (V G)) (marks : Fin 2 → V G)
    (ha : ∀ x ∈ a, LinearMap.range (row x) ≤ a)
    (hb : ∀ x ∈ b, LinearMap.range (row x) ≤ b)
    (hd : dummy G 11 ∈ a)
    (hr : ∀ r ∈ R, pad (completedFoxDerivative G (letters p q) r) ∈
      (a ⊔ b) ⊔ (⨆ i, LinearMap.range (row (marks i))) ⊔ W G n) :
    LinearMap.ker (boundary (append (letters p q))) ≤
      (a ⊔ b) ⊔ (⨆ i, LinearMap.range (row (marks i))) ⊔ W G n :=
  boundary_cover_mod p hp R hR q hq hn _
    (((stable_of_range ha).sup (stable_of_range hb)).sup
      (Stable.iSup fun i => stable_row (marks i)))
    (Submodule.mem_sup_left (Submodule.mem_sup_left hd)) hr

end
end UnitDistance.BinaryTower.CoinFive.Cover
