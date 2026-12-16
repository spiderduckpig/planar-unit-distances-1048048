module

public import UnitDistance.BinaryTower.CoinFiveFoxPush

@[expose] public section

/-! The pivot and normalized coordinate specialization. -/
namespace UnitDistance.BinaryTower.Presentation.CoinFox
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

open GroupAugmentation
open DirectGrowth (binaryRows allRows push push_mem)
open DirectGrowth.ExtendField (Vec liftVec includeK delta_map)
open scoped Classical
variable {M U G I : Type} [Field M] [Algebra k M] [Group U] [Group G]

open MixedTower.Groups (Source)
open DirectRelations.Eleven (Γ LocalGal res)
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

variable {D : Type} [Group D] [TopologicalSpace D] [DiscreteTopology D]


variable {t : ℕ}

def pad (a : Fin t → SixGrowth.V G) (i : Fin 12) : SixGrowth.V G :=
  if h : i.val < t then a ⟨i.val,h⟩ else 0

theorem pad_cast (ht : t ≤ 12) (a : Fin t → SixGrowth.V G) (i : Fin t) :
    pad a (Fin.castLE ht i) = a i := by simp [pad,i.isLt]

theorem lift_single (i : Fin 12) :
    liftVec M (Pi.single i (1 : A k U)) = Pi.single i 1 := by
  funext j
  simp only [liftVec,Pi.single_apply]
  split <;> simp

theorem subst_single (q : U →* G) (v : Fin 12 → SixGrowth.V G) (i : Fin 12) :
    substVec q v (Pi.single i 1) = v i := by
  funext j
  change ∑ a, induced k U q ((Pi.single i (1 : A k U) : SixGrowth.V U) a) * v a j = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro a _ h; simp [Pi.single_eq_of_ne h]
  · simp

theorem push_pivot (P : DirectRelations.Eleven.Presentation) (j : Fin 2) (ht : t ≤ 12)
    (x₀ : LocalGal j) (x : Fin t → LocalGal j) (l₀ : Source) (l : Fin t → Source)
    (hl₀ : P.π l₀ = res j x₀) (hl : ∀ i, P.π (l i) = res j (x i))
    {q : Γ →* G} (F : P.FoxImage q) (δ : LocalGal j →ₜ* D) (s : D →* U)
    (q' : U →* G) (hq : ∀ σ, q (res j σ) = q' (s (δ σ)))
    (S : Submodule (A M U) (Vec M U)) (c : D → Vec M U ⧸ S)
    (hc : ∀ a b, c (a*b) = c a + GroupAugmentation.delta M (s a) • c b)
    (h₀ : c (δ x₀) = 0) (hF : F.D l₀ = 0)
    (hw : ∀ i, c (δ (x i)) = S.mkQ (Pi.single (Fin.castLE ht i) 1))
    (b : ℕ → Vec M U) (J : Finset ℕ) (hS : ∀ y ∈ S, y ∈ allRows b J)
    (z : CompletedWords (Fin (t+1))) (hz : δ (completionMap (Fin.cons x₀ x) z) = 1) :
    F.D (completionMap (Fin.cons l₀ l) z) ∈
      push q' (pad (F.D ∘ l)) (binaryRows b J) := by
  apply push_words P j (Fin.cons x₀ x) (Fin.cons l₀ l) _ F δ s q' hq _ S c hc
    (Fin.cons 0 fun i => Pi.single (Fin.castLE ht i) 1) _ _ b J hS z hz
  · intro i
    cases i using Fin.cases with
    | zero => simpa using hl₀
    | succ i => simpa using hl i
  · intro i
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero,h₀]
      exact (map_zero (send S)).symm
    | succ i => simp [lift_single,hw]
  · intro i
    cases i using Fin.cases with
    | zero => simp [hF]
    | succ i => simp [subst_single,pad_cast]

end
end UnitDistance.BinaryTower.Presentation.CoinFox
