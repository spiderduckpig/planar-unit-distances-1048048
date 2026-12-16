module

public import UnitDistance.BinaryTower.MarkStageCriterion

@[expose] public section

/-! The constant and diagonal linear readings of the trimmed
Fox cocycle are the actual signs and carries of the presentation. -/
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

theorem same_on_source (f g : Source → k) (hf : IsLocallyConstant f) (hg : IsLocallyConstant g)
    (hm : ∀ a b, f (a*b) - g (a*b) = (f a - g a) + (f b - g b))
    (he : ∀ i, f (sourceGen i) = g (sourceGen i)) (r : Source) : f r = g r := by
  let h : Source →* Multiplicative k :=
    { toFun := fun a => Multiplicative.ofAdd (f a - g a)
      map_one' := by
        have u := hm 1 1
        rw [one_mul] at u
        exact congrArg Multiplicative.ofAdd (add_left_cancel (u.symm.trans (add_zero _).symm))
      map_mul' := fun a b => congrArg Multiplicative.ofAdd (hm a b) }
  have hh : h.comp (FreeGroup.lift gen) = 1 := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply,FreeGroup.lift_apply_of]
    exact congrArg Multiplicative.ofAdd (sub_eq_zero.mpr (he i))
  obtain ⟨w,rfl⟩ := eval_surj r
  have hopen : IsOpen {z : CompletedWords (Fin 11) |
      f (evaluate z) = f (evaluate w) ∧ g (evaluate z) = g (evaluate w)} :=
    ((hf {f (evaluate w)}).preimage evaluate.continuous).inter
      ((hg {g (evaluate w)}).preimage evaluate.continuous)
  obtain ⟨x,hx⟩ := (ProfiniteGrp.ProfiniteCompletion.denseRange
    (G := GrpCat.of (FreeGroup (Fin 11)))).exists_mem_open hopen ⟨w,rfl,rfl⟩
  change f (completionMap gen (wordCompletion _ x)) = f (evaluate w) ∧
    g (completionMap gen (wordCompletion _ x)) = g (evaluate w) at hx
  rw [completionMap_word] at hx
  rw [← hx.1,← hx.2]
  exact sub_eq_zero.mp (congrArg Multiplicative.toAdd (DFunLike.congr_fun hh x))

variable (ℓ : Fin 2 → Set Γ) (P : Presentation)
    {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]
    (q : Global ℓ →ₜ* G) (hq : Function.Surjective q)

def idx (i : Fin 9) : Fin 12 := Fin.castLE (by decide) i

theorem fox_gen (i : Fin 11) (j : Fin 9) :
    (fox ℓ P q hq).D (sourceGen i) (idx j) = if Fin.castAdd 2 j = i then 1 else 0 := by
  change trim (D (q.comp (source ℓ P)) (gen i)) (idx j) = _
  rw [D_gen _ (finite_two ℓ P q hq),trim,ite_eq_left (show (idx j).val < 9 from j.isLt)]
  change Fin.snoc (α := fun _ : Fin 12 => A k G) (Pi.single i (1 : A k G)) 0 (Fin.castSucc (Fin.castAdd 2 j)) = _
  rw [Fin.snoc_castSucc,Pi.single_apply]

theorem fox_aug (j : Fin 9) (r : Source) :
    augmentation k G ((fox ℓ P q hq).D r (idx j)) = (χ (P.π r)).toAdd (Fin.castAdd 2 j) := by
  let F := fox ℓ P q hq
  refine same_on_source (fun a => augmentation k G (F.D a (idx j)))
    (fun a => (χ (P.π a)).toAdd (Fin.castAdd 2 j)) (F.lc.comp fun z => augmentation k G (z (idx j))) ?_ ?_ ?_ r
  · intro S
    exact (isOpen_discrete {z : DirectRelations.Eleven.V | z.toAdd (Fin.castAdd 2 j) ∈ S}).preimage
      (χ.continuous.comp P.π.continuous)
  · intro a b
    rw [F.product,Pi.add_apply,map_add,map_mul,augmentation_delta,one_mul,map_mul,map_mul]
    change _ - ((χ (P.π a)).toAdd (Fin.castAdd 2 j) + (χ (P.π b)).toAdd (Fin.castAdd 2 j)) = _
    abel
  · intro i
    dsimp only [F]
    rw [fox_gen,P.gen]
    change _ = (Pi.single i (1:k) : Fin 11 → k) (Fin.castAdd 2 j)
    rw [Pi.single_apply]
    split <;> simp

theorem fox_positive (r : Source) (hr : P.π r = 1) :
    positive ((fox ℓ P q hq).D r) := by
  intro i
  by_cases hi : i.val < 9
  · have h := fox_aug ℓ P q hq ⟨i.val,hi⟩ r
    rw [hr,map_one] at h
    exact h
  change augmentation k G (trim _ i) = 0
  rw [trim,ite_eq_right hi,map_zero]

def matrix (c : Fin 9 → Character G) (r : Source) (i j : Fin 9) : k :=
  augmentation k G ((c i).D ((fox ℓ P q hq).D r (idx j)))

theorem matrix_diag (c : Fin 9 → Character G)
    (hc : ∀ i g, (c i).val (q (quotient ℓ g)) = (χ g).toAdd (Fin.castAdd 2 i))
    (j : Fin 9) (r : Source) :
    matrix ℓ P q hq c r j j = (P.readDiag (Fin.castAdd 2 j) r).central := by
  let F := fox ℓ P q hq
  let J := Fin.castAdd 2 j
  refine same_on_source (fun a => augmentation k G ((c j).D (F.D a (idx j))))
    (fun a => (P.readDiag J a).central)
    (F.lc.comp fun z => augmentation k G ((c j).D (z (idx j)))) ?_ ?_ ?_ r
  · intro S
    exact (isOpen_discrete {z : DirectRelations.Eleven.Diag J | z.central ∈ S}).preimage
      (P.readDiag J).continuous
  · intro a b
    rw [F.product,Pi.add_apply,map_add,Character.leibniz,Character.deltaD,
      map_add,map_add,map_mul,map_mul,map_smul,augmentation_delta,smul_eq_mul,mul_one,one_mul,
      map_mul,ClassTwo.GroupModel.mul_central,P.read_base,P.read_base]
    have hx := hc j (P.π a)
    change (c j).val ((q.comp (quotient ℓ)).toMonoidHom (P.π a)) = _ at hx
    rw [hx,show augmentation k G (F.D b (idx j)) = _ from fox_aug ℓ P q hq j b]
    change _ - (_ + _ + (χ (P.π a)).toAdd J * (χ (P.π b)).toAdd J) = _
    unfold J
    abel
  · intro i
    dsimp only [F]
    rw [fox_gen,DirectRelations.Eleven.Presentation.readDiag,
      (FiniteFreeProTwo.isFree 11).liftHom_apply]
    split <;> simp [Character.one]

end
end UnitDistance.BinaryTower.ProfileDirect.MarkStage
