module

public import UnitDistance.BinaryTower.CoinFiveCoverStage

@[expose] public section

/-! Present H by closed normal generation in the free pro-two group.
Derivatives of the displayed relators then cover every true relation,
and the characteristic quotient contributes only deep derivatives. -/
namespace UnitDistance.BinaryTower.CoinFive.Cover
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

open GroupAugmentation
open FiniteFreeProTwo (Carrier generator isFree)
open ProCGroups.Presentations
set_option backward.isDefEq.respectTransparency false
local notation "k" => ZMod 2

variable {ι G : Type} [Group G] {d : ℕ}

def Stable (T : Submodule k (ι → A k G)) : Prop :=
  ∀ x ∈ T, ∀ a : A k G, (fun i => a * x i) ∈ T

theorem Stable.relations [Fintype ι] [Finite G]
    {T : Submodule k (ι → A k G)} (ht : Stable T)
    (s : ι → G) (R : Set (CompletedWords ι))
    (hr : ∀ r ∈ R, completedFoxDerivative G s r ∈ T)
    {x : ι → A k G} (hx : x ∈ completedFoxRelationModule G s R) : x ∈ T := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r,hr',rfl⟩ := hx
    exact hr r hr'
  | zero => exact T.zero_mem
  | add _ _ _ _ h h' => exact T.add_mem h h'
  | smul a x _ hx => exact ht x hx a

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [Finite G] [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology G]

def letters (p : Carrier d →ₜ* H) (q : H →ₜ* G) (i : Fin d) :=
  q (p (generator d i))

omit [IsTopologicalGroup H] [T2Space H] [Finite G] [IsTopologicalGroup G] [DiscreteTopology G] in
theorem lift_letters (p : Carrier d →ₜ* H) (q : H →ₜ* G) :
    FreeGroup.lift (letters p q) =
      (q.comp p).toMonoidHom.comp (FreeGroup.lift (generator d)) := by
  apply FreeGroup.lift.symm.injective
  funext i
  change FreeGroup.lift (letters p q) (FreeGroup.of i) =
    q (p (FreeGroup.lift (generator d) (FreeGroup.of i)))
  rw [FreeGroup.lift_apply_of,FreeGroup.lift_apply_of]
  rfl

omit [IsTopologicalGroup H] [T2Space H] [IsTopologicalGroup G] in
theorem evaluation (p : Carrier d →ₜ* H) (q : H →ₜ* G) (r : CompletedWords (Fin d)) :
    completedWordEvaluation G (letters p q) r = q (p (completionMap (generator d) r)) := by
  have hc : Continuous (completedWordEvaluation G (letters p q)) := by
    let f : ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (FoxAffine k G (ι := Fin d))) → G :=
      fun z => z.right
    have hf : Continuous f := continuous_of_discreteTopology
    exact hf.comp (completedFoxLift G (letters p q)).hom.continuous_toFun
  have hh : completedWordEvaluation G (letters p q) =
      fun x => q (p (completionMap (generator d) x)) := by
    apply (ProfiniteGrp.ProfiniteCompletion.denseRange
      (G := GrpCat.of (FreeGroup (Fin d)))).equalizer hc
      ((q.comp p).continuous.comp (completionMap (generator d)).continuous)
    funext w
    change completedWordEvaluation G (letters p q) (wordCompletion _ w) =
      q (p (completionMap (generator d) (wordCompletion _ w)))
    rw [completedWordEvaluation_word,completionMap_word,lift_letters]
    rfl
  exact congrFun hh r

omit [IsTopologicalGroup H] [T2Space H] [Finite G] in
theorem span_letters (p : Carrier d →ₜ* H) (hp : Function.Surjective p)
    (q : H →ₜ* G) (hq : Function.Surjective q) :
    Subgroup.closure (Set.range (letters p q)) = ⊤ :=
  generates_of_freeProTwo_surjective _ (isFree d) (q.comp p) (hq.comp hp)

theorem cover_free (p : Carrier d →ₜ* H) (hp : Function.Surjective p)
    (R : Set (CompletedWords (Fin d)))
    (hR : p.toMonoidHom.ker = closedNormalClosure (completionMap (generator d) '' R))
    (q : H →ₜ* G) (hq : Function.Surjective q) {n : ℕ}
    (hn : q.toMonoidHom.ker ≤ level H n)
    (T : Submodule k (Fin d → A k G)) (ht : Stable T)
    (hr : ∀ r ∈ R, completedFoxDerivative G (letters p q) r ∈ T) :
    LinearMap.ker (foxMap k G (letters p q)) ≤ T ⊔ coefficientPower k G n := by
  have hfree := isFree d
  have hπ := completionMap_surjective _ hfree.generates_range
  have hg := isPGroup_of_freeProTwo_surjective _ hfree (q.comp p) (hq.comp hp)
  have hrel (r) (hr' : r ∈ R) : completedWordEvaluation G (letters p q) r = 1 := by
    rw [evaluation]
    have hh : completionMap (generator d) r ∈ p.toMonoidHom.ker := by
      rw [hR]
      exact subset_closedNormalClosure _ ⟨r,hr',rfl⟩
    rw [show p (completionMap (generator d) r) = 1 from hh,map_one]
  apply cover (p.comp (completionMap (generator d))) (hp.comp hπ)
    q.toMonoidHom hn _ (span_letters p hp q hq) _ T
  · intro r h
    have hu : completionMap (generator d) r ∈ closedNormalClosure
        (completionMap (generator d) '' R) := by rw [← hR]; exact h
    exact ht.relations _ R hr (completedFoxDerivative_mem_of_proTwoConsequence G _ hg R hrel r
      (completedProTwoConsequence_of_normalClosure _ hfree R r hu))
  intro w
  rw [lift_letters]
  change q (p (completionMap (generator d) (wordCompletion _ w))) = q (p _)
  rw [completionMap_word]

end
end UnitDistance.BinaryTower.CoinFive.Cover
