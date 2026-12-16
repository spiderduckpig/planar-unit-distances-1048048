module

public import UnitDistance.BinaryTower.DirectPrice
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-! Independent signs on the kernel measure a loss of first-layer dimensions. -/
namespace UnitDistance.BinaryTower.DirectGrowth
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open GroupAugmentation Module TenGrowth
open SixGrowth (rank_map Character)
open TameGrowth (read read_delta read_zero)
open scoped Classical
noncomputable section

variable {d : ℕ} {G Q : Type} [Group G] [Group Q]

def Separates (f : G →* Q) (χ : Fin d → Character G) : Prop :=
  ∀ s : Finset (Fin d), s.Nonempty → ∃ g, f g = 1 ∧ (∑ i ∈ s, (χ i).val g) ≠ 0

def inspect (χ : Fin d → Character G) : A k G →ₗ[k] (Fin d → k) :=
  LinearMap.pi (fun i => read (χ i))

theorem coordinates (l : Dual k (Fin d → k)) :
    ∃ s : Finset (Fin d), ∀ v, l v = ∑ i ∈ s, v i := by
  let e (i : Fin d) : Fin d → k := fun j => if i=j then 1 else 0
  refine ⟨Finset.univ.filter (fun i => l (e i) = 1),fun v => ?_⟩
  have he : ∑ i, v i • e i = v := by
    funext j
    simp [Finset.sum_apply,e]
  calc
    l v = l (∑ i, v i • e i) := congrArg l he.symm
    _ = _ := by
      rw [map_sum,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      have ht (a : k) : a = 0 ∨ a = 1 := by revert a; decide +kernel
      rcases ht (l (e i)) with h|h <;> simp [map_smul,h]

theorem detects {f : G →* Q} {χ : Fin d → Character G} (h : Separates f χ) :
    (power k G 1 ⊓ LinearMap.ker (induced k G f).toLinearMap : Submodule k (A k G)).map
      (inspect χ) = ⊤ := by
  by_contra h'
  obtain ⟨l,hl,he⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr h') inferInstance
  obtain ⟨s,hs⟩ := coordinates l
  have hn : s.Nonempty := by
    by_contra! hempty
    apply hl
    apply LinearMap.ext
    intro v
    rw [hs,hempty,Finset.sum_empty]
    rfl
  obtain ⟨g,hg,hw⟩ := h s hn
  let x := delta k g - 1
  have hx : x ∈ power k G 1 := by simp [x,power_one]
  have hf : x ∈ LinearMap.ker (induced k G f).toLinearMap := by
    change induced k G f (delta k g - 1) = 0
    rw [map_sub,induced_delta,hg,delta_one,map_one,sub_self]
  have hz : l (inspect χ x) = 0 := by
    rw [← Submodule.mem_bot k,← he]
    exact ⟨_,⟨x,⟨hx,hf⟩,rfl⟩,rfl⟩
  rw [hs] at hz
  apply hw
  simpa only [inspect,LinearMap.pi_apply,x,read_delta] using hz

theorem drop [Fintype G] [Fintype Q] (f : G →* Q) (hf : Function.Surjective f)
    {χ : Fin d → Character G} (h : Separates f χ) :
    layer Q 1 + d ≤ layer G 1 := by
  let L := (induced k G f).toLinearMap
  have hmap (n : ℕ) : (power k G n).map L = power k Q n := by
    refine le_antisymm ?_ (power_lift f hf n)
    rintro _ ⟨x,hx,rfl⟩
    exact induced_mem_power k G f n x hx
  let U : Submodule k (A k G) := power k G 1 ⊓ LinearMap.ker L
  have hr := rank_map U (inspect χ)
  have htop : U.map (inspect χ) = ⊤ := detects h
  rw [htop,finrank_top,finrank_fintype_fun_eq_card,Fintype.card_fin] at hr
  have hi : power k G 2 ⊓ LinearMap.ker L ≤ U ⊓ LinearMap.ker (inspect χ) := by
    intro x hx
    exact ⟨⟨power_succ_le k G 1 hx.1,hx.2⟩,LinearMap.mem_ker.mpr (funext fun i =>
      read_zero _ hx.1)⟩
  have hd := Submodule.finrank_mono hi
  have h₁ := rank_map (power k G 1) L
  have h₂ := rank_map (power k G 2) L
  rw [hmap] at h₁ h₂
  have hn := Submodule.finrank_mono (power_succ_le k Q 1)
  have aux {x y a b p q r n : ℕ} (u : x + p = a) (v : y + q = b)
      (w : n + r = p) (z : q ≤ r) (e : y ≤ x) : x-y+n ≤ a-b := by omega
  exact aux h₁ h₂ hr hd hn

end

end UnitDistance.BinaryTower.DirectGrowth
