module

public import UnitDistance.BinaryTower.CoinFiveCoverSeries
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import Mathlib.Topology.Algebra.Group.Quotient

@[expose] public section

/-! Take the topological closure of the iterated square series. These
fully invariant subgroups are open in every topologically finitely
generated group, and descend along compact presentations. -/
namespace UnitDistance.BinaryTower.CoinFive.Cover
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

variable {G H : Type} [Group G] [Group H]
    [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace H] [IsTopologicalGroup H]

def level (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (n : ℕ) : Subgroup G := (series G n).topologicalClosure

instance level_normal (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (n : ℕ) : (level G n).Normal := Subgroup.is_normal_topologicalClosure _

instance level_closed (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (n : ℕ) : IsClosed (level G n : Set G) := Subgroup.isClosed_topologicalClosure _

theorem level_le (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (n : ℕ) : level G (n+1) ≤ level G n :=
  Subgroup.topologicalClosure_mono (series_le G n)

theorem level_map (f : G →ₜ* H) {n : ℕ} {x : G} (h : x ∈ level G n) :
    f x ∈ level H n := by
  apply map_mem_closure f.continuous (show x ∈ _root_.closure (series G n : Set G) from h)
  exact fun y hy => series_map f.toMonoidHom n ⟨y,hy,rfl⟩

theorem level_lift [CompactSpace G] [T2Space H] (f : G →ₜ* H) (hf : Function.Surjective f)
    {n : ℕ} {y : H} (hy : y ∈ level H n) : ∃ x ∈ level G n, f x = y := by
  have hs : series H n ≤ (level G n).map f.toMonoidHom := by
    rw [← series_surjective f.toMonoidHom hf n]
    exact Subgroup.map_mono (Subgroup.le_topologicalClosure _)
  have hc : IsClosed ((level G n).map f.toMonoidHom : Set H) :=
    ((level_closed G n).isCompact.image f.continuous).isClosed
  exact (series H n).topologicalClosure_minimal hs hc hy

omit [IsTopologicalGroup H] in
theorem retain [T2Space H] (f : G →ₜ* H) (h : ∀ x, f x ^ 2 = 1) (n : ℕ) :
    level G (n+1) ≤ f.toMonoidHom.ker := by
  apply Subgroup.topologicalClosure_minimal
  · rw [series,squares]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x,_,rfl⟩
    exact (map_pow f x 2).trans (h x)
  exact isClosed_singleton.preimage f.continuous

variable {A : Type} [Group A] [Group.FG A]

theorem finite
    (s : A →* G) (hs : DenseRange s) (n : ℕ) : Finite (G ⧸ level G n) := by
  let q := QuotientGroup.mk' (level G n)
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
  have hd : DenseRange (q ∘ s) := hq.denseRange.comp hs QuotientGroup.continuous_mk
  have h : series A n ≤ (q.comp s).ker := by
    intro x hx
    exact (QuotientGroup.eq_one_iff _).mpr ((series G n).le_topologicalClosure
      (series_map s n ⟨x,hx,rfl⟩))
  let t := QuotientGroup.lift (series A n) (q.comp s) h
  apply Finite.of_surjective t
  intro y
  have hi : Set.range (q ∘ s) ⊆ Set.range t := by
    rintro _ ⟨x,rfl⟩
    exact ⟨QuotientGroup.mk' _ x,rfl⟩
  exact closure_minimal hi (Set.finite_range t).isClosed (hd y)

theorem isOpen (s : A →* G) (hs : DenseRange s) (n : ℕ) :
    IsOpen (level G n : Set G) := by
  have h : (level G n).FiniteIndex := Subgroup.finiteIndex_iff_finite_quotient.mpr (finite s hs n)
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ (level_closed G n)

end
end UnitDistance.BinaryTower.CoinFive.Cover
