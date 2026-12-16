module

public import UnitDistance.BinaryTower.CoinFiveFoxCompare
public import UnitDistance.BinaryTower.DirectRestriction
public import UnitDistance.BinaryTower.DirectRowImage

@[expose] public section

/-! A word trivial in the finite local quotient has global Fox
row inside the pushforward of the binary local relation space. -/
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

theorem push_words (P : DirectRelations.Eleven.Presentation) (j : Fin 2)
    (x : I → LocalGal j) (l : I → Source) (hl : ∀ i, P.π (l i) = res j (x i))
    {q : Γ →* G} (F : P.FoxImage q) (δ : LocalGal j →ₜ* D) (s : D →* U)
    (q' : U →* G) (hq : ∀ σ, q (res j σ) = q' (s (δ σ))) (v : Fin 12 → SixGrowth.V G)
    (S : Submodule (A M U) (Vec M U)) (c : D → Vec M U ⧸ S)
    (hc : ∀ a b, c (a*b) = c a + GroupAugmentation.delta M (s a) • c b)
    (w : I → SixGrowth.V U) (hw : ∀ i, c (δ (x i)) = S.mkQ (liftVec M (w i)))
    (hw' : ∀ i, F.D (l i) = substVec q' v (w i))
    (b : ℕ → Vec M U) (J : Finset ℕ) (hS : ∀ y ∈ S, y ∈ allRows b J)
    (z : CompletedWords I) (hz : δ (completionMap x z) = 1) :
    F.D (completionMap l z) ∈ push q' v (binaryRows b J) := by
  have hopen : IsOpen {a : CompletedWords I |
      F.D (completionMap l a) = F.D (completionMap l z) ∧ δ (completionMap x a) = 1} :=
    ((F.lc {F.D (completionMap l z)}).preimage (completionMap l).continuous).inter
      ((isOpen_discrete {(1:D)}).preimage (δ.continuous.comp (completionMap x).continuous))
  obtain ⟨a,ha⟩ := (ProfiniteGrp.ProfiniteCompletion.denseRange
    (G := GrpCat.of (FreeGroup I))).exists_mem_open hopen ⟨z,rfl,hz⟩
  change F.D (completionMap l (wordCompletion I a)) = _ ∧
    δ (completionMap x (wordCompletion I a)) = 1 at ha
  rw [completionMap_word,completionMap_word] at ha
  have eq : P.π.toMonoidHom.comp (FreeGroup.lift l) =
      (res j).toMonoidHom.comp (FreeGroup.lift x) := by
    apply FreeGroup.ext_hom
    intro i
    simp only [MonoidHom.comp_apply,FreeGroup.lift_apply_of]
    exact hl i
  have equiv (r : FreeGroup I) : q (P.π (FreeGroup.lift l r)) =
      q' (s (δ (FreeGroup.lift x r))) :=
    (congrArg q (DFunLike.congr_fun eq r)).trans (hq _)
  obtain ⟨y,hy,hy'⟩ := common q' v S (s.comp (δ.toMonoidHom.comp (FreeGroup.lift x)))
    (fun r => c (δ (FreeGroup.lift x r))) (fun r => F.D (FreeGroup.lift l r))
    (fun r t => by rw [map_mul,map_mul,hc]; rfl)
    (fun r t => by rw [map_mul,F.product,equiv]; rfl)
    (fun i => ⟨w i,by rw [FreeGroup.lift_apply_of]; exact hw i,
      by rw [FreeGroup.lift_apply_of]; exact hw' i⟩) a
  have c1 : c 1 = 0 := by
    have h := hc 1 1
    rw [one_mul,map_one,delta_one,one_smul] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  rw [ha.2,c1] at hy
  rw [← ha.1,hy']
  have hmem : y ∈ binaryRows b J := hS _ ((Submodule.Quotient.mk_eq_zero _).mp hy.symm)
  exact push_mem q' v hmem

end
end UnitDistance.BinaryTower.Presentation.CoinFox
