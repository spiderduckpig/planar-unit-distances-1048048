module

public import UnitDistance.BinaryTower.CoinFiveSquareWitness
public import UnitDistance.BinaryTower.CoinFiveMark

@[expose] public section

/-! Assemble two local row spaces and a single shared normal generator.
The spare coordinates restore the untrimmed boundary. Neither the
local kernels nor their lifted presentations need coincide. -/
namespace UnitDistance.BinaryTower.ProfileDirect.MarkStage
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
set_option backward.privateInPublic true
noncomputable section

open DirectRelations.Eleven (Γ χ Presentation)
open UnitDistance.MixedTower.Groups (sourceGen)
open CoinFive.Cover
open GroupAugmentation
open SixGrowth (positive Character)
local notation "k" => ZMod 2

open SixGrowth (V W cost cost_sup hilbert row)
open DirectGrowth (Rows A8 A10 tD directPlan)
variable (ℓ : Fin 2 → Set Γ) (P : Presentation)
    {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Fintype G]
    (q : Global ℓ →ₜ* G) (hq : Function.Surjective q)

    (c : Fin 9 → Character G)


theorem fox_pivot (j : Fin 2) :
    (fox ℓ P q hq).D (sourceGen (Fin.natAdd 9 j)) = 0 := by
  funext i
  by_cases hi : i.val < 9
  · let u : Fin 9 := ⟨i.val,hi⟩
    have hn : Fin.castAdd 2 u ≠ Fin.natAdd 9 j := by
      intro h
      have := congrArg Fin.val h
      change i.val = 9+j.val at this
      omega
    exact (fox_gen ℓ P q hq _ u).trans (ite_eq_right hn)
  change trim _ i = 0
  rw [trim,ite_eq_right hi]

structure LocalRows (M : ℕ) (j : Fin 2) where
  a : Submodule k (V G)
  stable : Presentation.Stable a
  cost : SixGrowth.cost directPlan (W G) a M ≤
    (if j = 0 then (A8:ℝ) else (A10:ℝ)) * hilbert directPlan G M
  lift : ∀ g ∈ ℓ j, ∃ x, P.π x = g ∧ (fox ℓ P q hq).D x ∈ a
  r : Source
  relation : P.π r = 1
  diag : (P.readDiag 5 r).central = 1
  mem : (fox ℓ P q hq).D r ∈ a
  square : j = 0 → SquareWitness (matrix ℓ P q hq c r)

variable [IsTopologicalGroup G] {n M : ℕ}

def global_rows
    (hk : q.toMonoidHom.ker ≤ level (Global ℓ) n)
    (hc : ∀ i g, (c i).val (q (quotient ℓ g)) = (χ g).toAdd (Fin.castAdd 2 i))
    (hm : Nat.card G ≤ M) (hn : n ≤ M)
    (hasDiag : ∃ v : Fin 9 → G, Nonempty (CoinFive.Rows v 8))
    (a : LocalRows ℓ P q hq c M 0) (b : LocalRows ℓ P q hq c M 1) :
    Rows G n M := by
  let F := fox ℓ P q hq
  have htwo := finite_two ℓ P q hq
  have hka := P.normally 5 a.r a.relation a.diag
  have hkb := P.normally 5 b.r b.relation b.diag
  refine {
    generators := append (letters (source ℓ P) q)
    span := append_span (span_letters _ (source_onto ℓ P) q hq)
    group := htwo
    quadratic := hasDiag
    full := hm
    depth := hn
    a := a.a ⊔ spare G
    b := b.a
    ma := ?_
    mb := by simpa only [ite_eq_right (by decide : (1:Fin 2) ≠ 0)] using b.cost
    marks := markRows ℓ P q
    delayed := marks_positive _ htwo _
    killed := ?_
    common := F.D a.r
    starts := fox_positive ℓ P q hq _ a.relation
    indices := columns
    sharedColumns := independent ℓ P q hq c hc _ a.relation a.diag (a.square rfl)
    left := (a.stable _ a.mem).trans le_sup_left
    right := (F.common a.stable b.stable hka hkb a.mem b.mem).trans inf_le_right
    cover := ?_ }
  · rw [add_mul]
    exact (cost_sup directPlan (W G) _ _ _).trans
      (add_le_add (by simpa using a.cost) (spare_cost directPlan _))
  · intro i
    refine ⟨c 0,q (quotient ℓ (markedFrob i)),?_,
      marks_killed P.π (quotient ℓ) q htwo (project_ker ℓ markedFrob)
        (markWords P) (markWords_spec P) i⟩
    rw [hc]
    exact marked_sign i
  · refine cover ℓ P q hq hk a.stable b.stable ?_ ?_
    · intro x hx
      have h := F.consequence a.stable hka a.mem x hx
      apply Submodule.mem_sup_left
      exact h ⟨1,by funext i; change (1 : A k G) * F.D x i = _; rw [one_mul]⟩
    · intro j g hg
      fin_cases j
      · obtain ⟨x,hx,hy⟩ := a.lift _ hg
        exact ⟨x,hx,Submodule.mem_sup_left hy⟩
      · obtain ⟨x,hx,hy⟩ := b.lift _ hg
        exact ⟨x,hx,Submodule.mem_sup_right hy⟩

end
end UnitDistance.BinaryTower.ProfileDirect.MarkStage
