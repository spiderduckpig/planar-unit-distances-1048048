module

public import UnitDistance.BinaryTower.DirectSource
public import UnitDistance.BinaryTower.GroupPrice
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

/-! Transfer a shared normal generator to the full left row modules, using
only the finite Fox cocycle law and local constancy. -/

noncomputable section
open WithZero NumberField IsDedekindDomain
open scoped NumberField
open UnitDistance.MixedTower.Relations

namespace UnitDistance.BinaryTower.DirectRelations

open ProCGroups ProCGroups.ProC ProCGroups.Presentations
open GroupAugmentation SixGrowth
open UnitDistance.MixedTower.Groups (Source)

open scoped Classical

namespace Eleven
namespace Presentation
variable (P : Presentation) {G : Type} [Group G]

/-- A finite-stage Fox cocycle, allowing substitution of words for each source letter. -/
structure FoxImage (q : Γ →* G) where
  D : Source → SixGrowth.V G
  lc : IsLocallyConstant D
  one : D 1 = 0
  product : ∀ x y, D (x*y) = D x + fun i => delta k (q (P.π x)) * D y i

def Stable (T : Submodule k (SixGrowth.V G)) : Prop :=
  ∀ v ∈ T, LinearMap.range (row v) ≤ T

namespace FoxImage
variable {P} {q : Γ →* G} (F : P.FoxImage q)

theorem on_kernel {x : Source} (hx : P.π x = 1) (y : Source) :
    F.D (x*y) = F.D x + F.D y := by
  rw [F.product,hx,map_one,delta_one]
  simp

theorem on_inv {x : Source} (hx : P.π x = 1) : F.D x⁻¹ = -F.D x := by
  have he := F.on_kernel hx x⁻¹
  rw [mul_inv_cancel,F.one] at he
  exact eq_neg_of_add_eq_zero_right he.symm

theorem on_conj {x : Source} (hx : P.π x = 1) (g : Source) :
    F.D (g*x*g⁻¹) = row (F.D x) (delta k (q (P.π g))) := by
  have he := F.product g g⁻¹
  rw [mul_inv_cancel,F.one] at he
  rw [F.product _ g⁻¹,map_mul,hx,mul_one,F.product g x,add_right_comm,← he,zero_add]
  rfl

def contained (T : Submodule k (SixGrowth.V G)) : Subgroup Source where
  carrier := {x | P.π x = 1 ∧ F.D x ∈ T}
  one_mem' := ⟨map_one _,F.one.symm ▸ T.zero_mem⟩
  mul_mem' := by
    rintro x y ⟨hx,ht⟩ ⟨hy,hs⟩
    exact ⟨by rw [map_mul,hx,hy,one_mul],by rw [F.on_kernel hx]; exact T.add_mem ht hs⟩
  inv_mem' := by
    rintro x ⟨hx,ht⟩
    exact ⟨by rw [map_inv,hx,inv_one],by rw [F.on_inv hx]; exact T.neg_mem ht⟩

theorem consequence {T : Submodule k (SixGrowth.V G)} (ht : Stable T)
    {r : Source} (hgen : closedNormalClosure ({r} : Set Source) = P.π.toMonoidHom.ker)
    (hr : F.D r ∈ T) (x : Source) (hx : P.π x = 1) :
    LinearMap.range (row (F.D x)) ≤ T := by
  have hc : IsClosed (F.contained T : Set Source) :=
    (ProCGroups.ContinuousMonoidHom.isClosed_ker P.π).inter
      (show IsClosed (F.D ⁻¹' (T : Set (SixGrowth.V G))) from ⟨F.lc (T : Set (SixGrowth.V G))ᶜ⟩)
  let _ : (F.contained T).Normal := by
    constructor
    rintro s ⟨hs,hts⟩ g
    refine ⟨by rw [map_mul,map_mul,map_inv,hs,mul_one,mul_inv_cancel],?_⟩
    rw [F.on_conj hs]
    exact ht _ hts ⟨_,rfl⟩
  have hle : P.π.toMonoidHom.ker ≤ F.contained T := by
    rw [← hgen]
    apply closedNormalClosure_le_closed_normal hc
    rintro s hs
    have hsr : s = r := hs
    subst s
    refine ⟨?_,hr⟩
    change r ∈ P.π.toMonoidHom.ker
    rw [← hgen]
    exact subset_closedNormalClosure _ (Set.mem_singleton _)
  exact ht _ (hle (show x ∈ P.π.toMonoidHom.ker from hx)).2

theorem common {T U : Submodule k (SixGrowth.V G)} (hT : Stable T) (hU : Stable U)
    {r s : Source} (hr : closedNormalClosure ({r} : Set Source) = P.π.toMonoidHom.ker)
    (hs : closedNormalClosure ({s} : Set Source) = P.π.toMonoidHom.ker)
    (h₁ : F.D r ∈ T) (h₂ : F.D s ∈ U) :
    LinearMap.range (row (F.D r)) ≤ T ⊓ U := by
  refine le_inf (hT _ h₁) (F.consequence hU hs h₂ r ?_)
  change r ∈ P.π.toMonoidHom.ker
  rw [← hr]
  exact subset_closedNormalClosure _ (Set.mem_singleton _)

end FoxImage
end Presentation
end Eleven

end UnitDistance.BinaryTower.DirectRelations
