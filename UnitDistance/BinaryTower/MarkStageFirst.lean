module

public import UnitDistance.BinaryTower.MarkStageGenerate

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

/-! A prescribed automorphism moving a square root can be chosen as
the first letter. When it dies in a quotient the other letters suffice. -/

noncomputable section

open scoped Classical
namespace UnitDistance.BinaryTower.ProfileDirect.MarkStage
namespace Letters

variable {K : Type} [Field K] [CharZero K]
local notation "Ω" => AlgebraicClosure K
local notation "G" => Gal(Ω/K)

open UnitDistance.MixedTower.Relations

variable [Finite (classes K)]

theorem enough (n : ℕ) (hc : Nat.card (classes K) ≤ 2^n) :
    ∃ x : Fin n → G, Generates x := by
  obtain ⟨x,h⟩ := select n (⊤ : Subgroup (classes K)) (by rwa [Subgroup.card_top])
  exact ⟨x,generates x (fun q => h q (Subgroup.mem_top _))⟩

theorem first (n : ℕ) (hc : Nat.card (classes K) ≤ 2^(n+1))
    (g : G) (a : K) (z : Ω) (hz : z^2 = algebraMap K Ω a) (hg : g z ≠ z) :
    ∃ x : Fin n → G, Generates (Fin.cons g x : Fin (n+1) → G) := by
  have ha : a ≠ 0 := by
    intro e
    have h0 : z = 0 := eq_zero_of_pow_eq_zero (by rw [hz,e,map_zero] : z^2 = 0)
    exact hg (by rw [h0,map_zero])
  let u := Units.mk0 a ha
  have hh : p u ∉ hidden g := mt (hidden_iff g u z hz).mp hg
  have hhalf : Nat.card (hidden g) ≤ 2^n :=
    half (le_top : hidden g ≤ ⊤) (Subgroup.mem_top _) hh (by rwa [Subgroup.card_top])
  obtain ⟨x,hx⟩ := select n (hidden g) hhalf
  refine ⟨x,generates _ (fun q hq => hx q ?_ ?_)⟩
  · simpa using hq 0
  · intro i
    simpa using hq i.succ

omit [Finite (classes K)] [CharZero K] in
theorem drop {D : Type} [Group D] [Finite D] [TopologicalSpace D] [DiscreteTopology D]
    (δ : G →ₜ* D) (hd : IsPGroup 2 D) (hs : Function.Surjective δ)
    {n : ℕ} (g : G) (x : Fin n → G) (hg : δ g = 1)
    (hx : Generates (Fin.cons g x : Fin (n+1) → G)) :
    Subgroup.closure (Set.range fun i => δ (x i)) = ⊤ := by
  apply top_unique
  rw [← hx D δ hd hs]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i,rfl⟩
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [hg]
  · simp only [Fin.cons_succ]
    apply Subgroup.subset_closure
    exact ⟨k,rfl⟩

end Letters

end UnitDistance.BinaryTower.ProfileDirect.MarkStage
