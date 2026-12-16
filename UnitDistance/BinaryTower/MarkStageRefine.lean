module

public import UnitDistance.BinaryTower.MarkStageLift
public import UnitDistance.Upstream.Yamaguchi.ProCGroups.Profinite.OpenSubgroups
public import UnitDistance.BinaryTower.MarkStageThrough

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

/-! Kernels stable under conjugation can be approximated by stable
open normal subgroups. The upper breaks and square relations persist
in each finite quotient, and the smaller kernel retains the chosen characters. -/

noncomputable section
open NumberField IsDedekindDomain
open scoped Classical NumberField
namespace UnitDistance.BinaryTower.ProfileDirect.MarkStage
open Direct (B)
open DirectRelations (Support d)
open DirectRelations.Eleven (Γ Omega χ)

open ProCGroups

namespace Lift
variable (C : Lift)

theorem continuous : Continuous C.σ := by
  have hJ : C.J.symm = C.J := by
    apply RingEquiv.ext
    intro x
    exact C.J.injective ((C.J.apply_symm_apply x).trans (C.square x).symm)
  refine RamificationTheory.Field.absoluteGaloisGroup.semilinear_conjugation_continuous
    Direct.j.toRingEquiv C.J C.base C.σ.toMonoidHom ?_
  intro g
  rw [hJ]
  rfl

def action : Γ ≃ₜ* Γ where
  toMulEquiv := C.σ
  continuous_toFun := C.continuous
  continuous_invFun := C.continuous

theorem action_sq (g : Γ) : C.action (C.action g) = g := C.act_sq g

variable (U : OpenNormalSubgroup Γ)

def refineKernel : OpenNormalSubgroup Γ :=
  U ⊓ OpenNormalSubgroup.comap C.σ.toMonoidHom C.continuous U

theorem refine_le : C.refineKernel U ≤ U := inf_le_left

theorem refine_stable : ∀ g ∈ C.refineKernel U, C.σ g ∈ C.refineKernel U := by
  intro g hg
  exact ⟨hg.2,show C.action (C.action g) ∈ U by rw [action_sq]; exact hg.1⟩

theorem refine_keeps {i : Fin 11} (h : Keeps U i) : Keeps (C.refineKernel U) i :=
  fun g hg => h g ((C.refine_le U) hg)

theorem refine_above {N : Subgroup Γ} (hn : N ≤ (U : Subgroup Γ))
    (hs : ∀ x ∈ N, C.σ x ∈ N) : N ≤ (C.refineKernel U : Subgroup Γ) :=
  fun {x} hx => ⟨hn hx,hn (hs x hx)⟩

end Lift

variable {H : Type} [Group H] (ρ : Γ →* H) (U : OpenNormalSubgroup Γ)
    (hk : ρ.ker ≤ (U : Subgroup Γ))

include hk

theorem keep_square (g : Γ) (hs : ρ g ^ 2 = 1) : projection U g ^ 2 = 1 := by
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff (g^2)).mpr (hk (by rw [MonoidHom.mem_ker,map_pow,hs]))

theorem keep_break (v : HeightOneSpectrum (𝓞 B)) {t : ℝ} (h : Through v ρ t) :
    Through v (projection U) t := by
  obtain ⟨E,hf,hg,hn,hu⟩ := h
  refine ⟨E,hf,hg,?_,hu⟩
  intro g hg
  exact (QuotientGroup.eq_one_iff (localMap v g)).mpr (hk (hn hg))

end UnitDistance.BinaryTower.ProfileDirect.MarkStage
