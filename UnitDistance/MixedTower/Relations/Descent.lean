module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.Topology.Instances.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
set_option maxHeartbeats 1500000

/-!
# A quadratic character on an index-two stabilizer

A nontrivial continuous character on the stabilizer of a square root
has an eigenvector. Multiplying this eigenvector by a conjugate will
give the square root of a quadratic norm.
-/

noncomputable section
namespace UnitDistance.MixedTower.Relations

open IntermediateField

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]

theorem sign_eigenvector (r : Ω) (χ : Gal(Ω/K) → ZMod 2) (hc : Continuous χ)
    (hadd : ∀ g h : Gal(Ω/K), g r = r → h r = r → χ (g*h) = χ g + χ h)
    (hne : ∃ g : Gal(Ω/K), g r = r ∧ χ g ≠ 0) :
    ∃ t : Ω, t ≠ 0 ∧ ∀ g : Gal(Ω/K), g r = r →
      g t = if χ g = 0 then t else -t := by
  obtain ⟨s,hs,hs'⟩ := hne
  have h0 : χ 1 = 0 := by
    have he := hadd 1 1 rfl rfl
    rwa [one_mul, left_eq_add] at he
  let H : Subgroup Gal(Ω/K) :=
    { carrier := {g | g r = r ∧ χ g = 0}
      one_mem' := ⟨rfl,h0⟩
      mul_mem' := by
        intro g h hg hh
        exact ⟨show g (h r) = r by rw [hh.1,hg.1], by rw [hadd g h hg.1 hh.1,hg.2,hh.2,add_zero]⟩
      inv_mem' := by
        intro g hg
        have he : g⁻¹ r = r := by
          change g.symm r = r
          exact g.symm_apply_eq.mpr hg.1.symm
        have h := hadd g g⁻¹ hg.1 he
        rw [mul_inv_cancel, h0, hg.2, zero_add] at h
        exact ⟨he,h.symm⟩ }
  have hcl : IsClosed (H : Set Gal(Ω/K)) := by
    have he : (H : Set Gal(Ω/K)) =
        (fixingSubgroup (IntermediateField.adjoin K {r}) : Set Gal(Ω/K)) ∩
          {g | χ g = 0} := by
      ext g
      change (g r = r ∧ χ g = 0) ↔ g ∈ (IntermediateField.adjoin K {r}).fixingSubgroup ∧ χ g = 0
      apply and_congr_left
      intro _
      constructor
      · intro hg
        rw [IntermediateField.mem_fixingSubgroup_iff]
        intro x hx
        let F := IntermediateField.adjoin K {r}
        have key : (g : Ω →ₐ[K] Ω).comp F.val = F.val := by
          apply IntermediateField.adjoin_algHom_ext
          intro y hy
          rw [Set.mem_singleton_iff] at hy
          subst hy
          exact hg
        exact congrArg (fun f : F →ₐ[K] Ω => f ⟨x,hx⟩) key
      · intro hg
        exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg r
          (IntermediateField.mem_adjoin_simple_self K r)
    rw [he]
    exact (InfiniteGalois.fixingSubgroup_isClosed (IntermediateField.adjoin K {r})).inter
      (isClosed_eq hc continuous_const)
  have hsf : s ∉ (fixedField H).fixingSubgroup := by
    have h := InfiniteGalois.fixingSubgroup_fixedField (⟨H,hcl⟩ : ClosedSubgroup Gal(Ω/K))
    change (fixedField H).fixingSubgroup = H at h
    rw [h]
    exact fun ht => hs' ht.2
  rw [IntermediateField.mem_fixingSubgroup_iff] at hsf
  push Not at hsf
  obtain ⟨a,ha,hs₀⟩ := hsf
  have fix (g : Gal(Ω/K)) (hg : g r = r) (hz : χ g = 0) : g a = a :=
    (mem_fixedField_iff H a).mp ha g ⟨hg,hz⟩
  have eq (g h : Gal(Ω/K)) (hg : g r = r) (hh : h r = r)
      (he : χ g = χ h) : g a = h a := by
    have hi : h⁻¹ r = r := h.symm_apply_eq.mpr hh.symm
    have hz := hadd h⁻¹ h hi hh
    rw [inv_mul_cancel,h0] at hz
    have hx := fix (h⁻¹ * g) (by change h⁻¹ (g r) = r; rw [hg,hi])
      (by rw [hadd _ _ hi hg,he,← hz])
    exact h.symm_apply_eq.mp hx
  refine ⟨a - s a,sub_ne_zero.mpr (Ne.symm hs₀),fun g hg => ?_⟩
  have hgs : (g*s) r = r := by change g (s r) = r; rw [hs,hg]
  rw [map_sub, ← AlgEquiv.mul_apply]
  split
  next hz =>
    rw [fix _ hg hz, eq _ _ hgs hs (by rw [hadd _ _ hg hs, hz, zero_add])]
  next hz =>
    have he : χ g = χ s :=
      (by decide +kernel : ∀ x y : ZMod 2, x ≠ 0 → y ≠ 0 → x = y) _ _ hz hs'
    rw [eq _ _ hg hs he, fix _ hgs (by rw [hadd _ _ hg hs, he]; exact
      (by decide +kernel : ∀ z : ZMod 2, z + z = 0) _), neg_sub]

end UnitDistance.MixedTower.Relations
