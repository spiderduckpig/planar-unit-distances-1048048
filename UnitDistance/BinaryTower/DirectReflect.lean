module

public import UnitDistance.BinaryTower.DirectEndpoint

@[expose] public section

/-! Descend the projected rank estimate to the binary field. Lift a
basis of the binary image, then extend its dual coordinates before taking
them to the larger field. No equality of kernels is assumed. -/
namespace UnitDistance.BinaryTower.DirectGrowth
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open Module Submodule Filtered
open SixGrowth (k seen)
open scoped Classical

variable {K V X I : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module k X] [Module.Finite k X]
  [Module.Finite K V] {W : ℕ → Submodule k X} {G : ℕ → Submodule K V}
  {j : X → V} {σ : k →+* K} {U : Submodule k X} {v : I → V}

def Extends (W : ℕ → Submodule k X) (G : ℕ → Submodule K V) (j : X → V)
    (σ : k →+* K) : Prop :=
  ∀ n (l : X →ₗ[k] k), W n ≤ LinearMap.ker l →
    ∃ f : V →ₗ[K] K, G (n+1) ≤ LinearMap.ker f ∧ ∀ x, f (j x) = σ (l x)

theorem reflect_rank (h : Extends W G j σ)
    (hs : ∀ x ∈ U, j x ∈ Submodule.span K (Set.range v)) (n : ℕ) :
    seen W U n ≤ (visible G v n : ℝ) := by
  let T := U.map (W n).mkQ
  let e := finrank k T
  let b := Module.finBasis k T
  have ha (i : Fin e) : ∃ z ∈ U, (W n).mkQ z = T.subtype (b i) := (b i).property
  choose z hz hz' using ha
  choose l hl using (fun i : Fin e => LinearMap.exists_extend (b.coord i))
  have hb (i : Fin e) : ∃ f : V →ₗ[K] K, G (n+1) ≤ LinearMap.ker f ∧
      ∀ r : Fin e, f (j (z r)) = if i = r then 1 else 0 := by
    obtain ⟨f,hf,he⟩ := h n ((l i).comp (W n).mkQ) (by
      intro x hx
      change l i ((W n).mkQ x) = 0
      rw [show (W n).mkQ x = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hx,map_zero])
    refine ⟨f,hf,fun r => ?_⟩
    rw [he,LinearMap.comp_apply,hz',← LinearMap.comp_apply,hl,Basis.coord_apply,
      Basis.repr_self,Finsupp.single_apply]
    simp [eq_comm]
  let y := fun i : Fin e => (G (n+1)).mkQ (j (z i))
  have hi : LinearIndependent K y := by
    rw [linearIndependent_iff']
    intro s a he i hmem
    obtain ⟨f,hf,hval⟩ := hb i
    have hm : (∑ r ∈ s, a r • j (z r)) ∈ G (n+1) := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change (G (n+1)).mkQ _ = 0
      simpa only [map_sum,map_smul] using he
    have hh := LinearMap.mem_ker.mp (hf hm)
    rw [map_sum,Finset.sum_eq_single_of_mem i hmem] at hh
    · simpa [hval] using hh
    intro r _ hr
    simp [hval,Ne.symm hr]
  have hp : span K (Set.range y) ≤
      span K (Set.range (fun i => (G (n+1)).mkQ (v i))) := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hl : span K (Set.range v) ≤
        (span K (Set.range (fun i => (G (n+1)).mkQ (v i)))).comap (G (n+1)).mkQ := by
      apply span_le.mpr
      rintro _ ⟨r,rfl⟩
      exact Submodule.subset_span ⟨r,rfl⟩
    exact hl (hs _ (hz i))
  have hh := Submodule.finrank_mono hp
  rw [finrank_span_eq_card hi,Fintype.card_fin] at hh
  exact Nat.cast_le.mpr hh

theorem reflect_cost {P : Plan} (hw : Antitone W) (h : Extends W G j σ)
    (hs : ∀ x ∈ U, j x ∈ span K (Set.range v)) {C : ℚ}
    (hb : ∀ n, Filtered.mass P.t n (visible G v) ≤ C) (M : ℕ) :
    SixGrowth.cost P W U M ≤ (C:ℝ) :=
  endpoint P (increasing hw U) (reflect_rank h hs) hb M

end UnitDistance.BinaryTower.DirectGrowth
