module

public import UnitDistance.BinaryTower.DirectFiniteRow
public import UnitDistance.GroupAugmentationLayerRanks

@[expose] public section

/-! The directions are actual differences of group elements of the
binary dimension subgroups, extended to the coefficient field and taken
modulo the next augmentation power. -/
namespace UnitDistance.BinaryTower.DirectGrowth
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open GroupAugmentation
open TenGrowth (k)
noncomputable section
namespace BasisChange

variable {K G : Type} [Field K] [Group G] [Algebra k K]
    {m n : ℕ} {x y : A K G}

def atoms (K G : Type) [Field K] [Group G] (n : ℕ) : Set (A K G) :=
  ((fun g => delta K g-1) '' (dimensionSubgroup k G n : Set G)) ∪
    (power K G (n+1) : Set (A K G))

def primitive (K G : Type) [Field K] [Group G] (n : ℕ) :=
  Submodule.span K (atoms K G n)

omit [Algebra k K] in
theorem deep : power K G (n+1) ≤ primitive K G n :=
  fun _ h => Submodule.subset_span (Or.inr h)

omit [Algebra k K] in
theorem atom {g : G} (hg : g ∈ dimensionSubgroup k G n) : delta K g-1 ∈ primitive K G n :=
  Submodule.subset_span (Or.inl ⟨g,hg,rfl⟩)

theorem source {g : G} (hg : g ∈ dimensionSubgroup k G n) : delta K g-1 ∈ power K G n := by
  have h : ExtendField.includeK K G (delta k g-1) ∈ power K G n :=
    ExtendField.lift_mem hg
  rwa [map_sub,ExtendField.delta_map,map_one] at h

theorem below : primitive K G n ≤ power K G n := by
  apply Submodule.span_le.mpr
  rintro _ (⟨g,hg,rfl⟩|hh)
  · exact source hg
  exact power_succ_le K G n hh

omit [Algebra k K] in
theorem aug_diff (g : G) : delta K g-1 ∈ power K G 1 := by
  rw [power_one,LinearMap.mem_ker]
  simp

omit [Algebra k K] in
theorem tangent : power K G 1 ≤ primitive K G 1 := by
  have f (z : A K G) : z-augmentation K G z • 1 ∈ primitive K G 1 := by
    induction z using MonoidAlgebra.induction_on with
    | of g =>
      change delta K g - augmentation K G (delta K g) • 1 ∈ _
      rw [augmentation_delta,one_smul]
      exact atom (aug_diff (K:=k) g)
    | add x y hx hy =>
      rw [map_add,add_smul,add_sub_add_comm]
      exact Submodule.add_mem _ hx hy
    | smul r x hx =>
      rw [map_smul,smul_assoc,← smul_sub]
      exact Submodule.smul_mem _ _ hx
  intro z hz
  rw [power_one] at hz
  have hh : augmentation K G z = 0 := hz
  simpa [hh] using f z

theorem bracket_atom {g h : G} (hg : g ∈ dimensionSubgroup k G m)
    (hh : h ∈ dimensionSubgroup k G n) :
    (delta K g-1)*(delta K h-1)-(delta K h-1)*(delta K g-1) ∈ primitive K G (m+n) := by
  have hc := commutator_mem k G hg hh
  have hi := deep (mul_mem_add K G (source hc) (aug_diff (h*g)))
  have he := (primitive K G (m+n)).add_mem hi (atom hc)
  rw [mul_sub,mul_one,sub_add_cancel,sub_mul,one_mul,delta_mul,
    show g*h*g⁻¹*h⁻¹*(h*g)=g*h by group] at he
  have hz : (delta K g-1)*(delta K h-1)-(delta K h-1)*(delta K g-1) =
      delta K (g*h) - delta K (h*g) := by
    rw [← delta_mul,← delta_mul]
    noncomm_ring
  rwa [hz]

theorem bracket_mem (hx : x ∈ primitive K G m) (hy : y ∈ primitive K G n) :
    x*y-y*x ∈ primitive K G (m+n) := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ ha hb => rw [add_mul,mul_add,add_sub_add_comm]; exact Submodule.add_mem _ ha hb
  | smul _ _ _ ha => rw [smul_mul_assoc,mul_smul_comm,← smul_sub];exact Submodule.smul_mem _ _ ha
  | mem x hx =>
    rcases hx with ⟨g,hg,rfl⟩|ha
    · induction hy using Submodule.span_induction with
      | zero => simp
      | add _ _ _ _ ha hb => rw [mul_add,add_mul,add_sub_add_comm]; exact Submodule.add_mem _ ha hb
      | smul _ _ _ ha => rw [mul_smul_comm,smul_mul_assoc,← smul_sub];exact Submodule.smul_mem _ _ ha
      | mem y hy =>
        rcases hy with ⟨h,hh,rfl⟩|hb
        · exact bracket_atom hg hh
        have hl := mul_mem_add K G (source hg) hb
        have hr := mul_mem_add K G hb (source hg)
        rw [show n+1+m=m+n+1 by omega] at hr
        exact deep ((power K G (m+n+1)).sub_mem hl hr)
    have hl := mul_mem_add K G ha (below hy)
    have hr := mul_mem_add K G (below hy) ha
    rw [show m+1+n=m+n+1 by omega] at hl
    rw [show n+(m+1)=m+n+1 by omega] at hr
    exact deep ((power K G (m+n+1)).sub_mem hl hr)

end BasisChange
end

end UnitDistance.BinaryTower.DirectGrowth
