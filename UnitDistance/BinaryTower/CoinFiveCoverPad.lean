module

public import UnitDistance.BinaryTower.CoinFiveCoverFree
public import UnitDistance.BinaryTower.CycleBoundary
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! Pass from eleven actual generators to the twelve-coordinate
boundary without changing any true derivative. Only one redundant
unit vector is required in the row space. -/
namespace UnitDistance.BinaryTower.CoinFive.Cover
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

open GroupAugmentation
open FiniteFreeProTwo (Carrier generator)
open ProCGroups.Presentations
open SixGrowth (V W boundary)
set_option backward.isDefEq.respectTransparency false
local notation "k" => ZMod 2

variable {G : Type} [Group G] {d : ℕ}

def append (s : Fin d → G) : Fin (d+1) → G := Fin.snoc s 1

def pad : (Fin d → A k G) →ₗ[k] (Fin (d+1) → A k G) where
  toFun x := Fin.snoc x 0
  map_add' := by
    intro x y
    funext i
    cases i using Fin.lastCases <;> simp
  map_smul' := by
    intro a x
    funext i
    cases i using Fin.lastCases <;> simp

def dummy (G : Type) [Group G] (d : ℕ) : Fin (d+1) → A k G :=
  Fin.snoc (fun _ => 0) 1

theorem append_span {s : Fin d → G} (hs : Subgroup.closure (Set.range s) = ⊤) :
    Subgroup.closure (Set.range (append s)) = ⊤ := by
  apply top_unique
  rw [← hs]
  apply Subgroup.closure_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨i.castSucc,by simp [append]⟩

theorem Stable.pad {T : Submodule k (Fin (d+1) → A k G)} (ht : Stable T) :
    Stable (T.comap Cover.pad) := by
  intro x hx a
  have he : Cover.pad (fun i => a*x i) = (fun i => a*Cover.pad x i) := by
    funext i
    cases i using Fin.lastCases <;> simp [Cover.pad]
  exact Submodule.mem_comap.mpr (he.symm ▸ ht _ (Submodule.mem_comap.mp hx) a)

theorem pad_power {n : ℕ} {x : Fin d → A k G} (hx : x ∈ coefficientPower k G n) :
    pad x ∈ coefficientPower k G n := by
  intro i _
  cases i using Fin.lastCases with
  | last => simp [pad]
  | cast i => simpa [pad] using hx i trivial

theorem pad_cover {s : Fin d → G} {T : Submodule k (Fin (d+1) → A k G)}
    {n : ℕ} (ht : Stable T) (hd : dummy G d ∈ T)
    (h : LinearMap.ker (foxMap k G s) ≤ T.comap pad ⊔ coefficientPower k G n) :
    LinearMap.ker (foxMap k G (append s)) ≤ T ⊔ coefficientPower k G n := by
  intro x hx
  let y := fun i : Fin d => x i.castSucc
  have hy : y ∈ LinearMap.ker (foxMap k G s) := by
    rw [LinearMap.mem_ker] at hx ⊢
    simpa [foxMap,Fin.sum_univ_castSucc,append,y] using hx
  obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp (h hy)
  let z := fun i => x (Fin.last d) * dummy G d i
  have hz : z ∈ T := ht _ hd _
  refine Submodule.mem_sup.mpr ⟨_,T.add_mem (Submodule.mem_comap.mp ha) hz,_,pad_power hb,?_⟩
  rw [add_right_comm,← map_add,he]
  funext i
  cases i using Fin.lastCases <;> simp [pad,z,dummy,y]

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [Fintype G] [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology G]

theorem boundary_cover (p : Carrier 11 →ₜ* H) (hp : Function.Surjective p)
    (R : Set (CompletedWords (Fin 11)))
    (hR : p.toMonoidHom.ker = closedNormalClosure (completionMap (generator 11) '' R))
    (q : H →ₜ* G) (hq : Function.Surjective q) {n : ℕ}
    (hn : q.toMonoidHom.ker ≤ level H n)
    (T : Submodule k (V G)) (ht : Stable T) (hd : dummy G 11 ∈ T)
    (hr : ∀ r ∈ R, pad (completedFoxDerivative G (letters p q) r) ∈ T) :
    LinearMap.ker (boundary (append (letters p q))) ≤ T ⊔ W G n :=
  pad_cover ht hd (cover_free p hp R hR q hq hn _ ht.pad hr)

end
end UnitDistance.BinaryTower.CoinFive.Cover
