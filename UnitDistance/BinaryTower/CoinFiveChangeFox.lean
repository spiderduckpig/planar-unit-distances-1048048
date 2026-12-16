module

public import UnitDistance.BinaryTower.CoinFiveChange

@[expose] public section

/-! Right multiplication on the output coordinates respects the left
Fox action and all filtration levels. The corrected derivative takes
the designated letters to literal coordinate vectors. -/
namespace UnitDistance.BinaryTower.CoinFive.Change
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

open GroupAugmentation
open DirectGrowth.ExtendField (rows)
open DirectCode (Fox)
variable {K U : Type} [Field K] [Group U] {t : ℕ}

def post (ht : t ≤ 12) (b : Fin t → Fin 12 → A K U) : DirectGrowth.ExtendField.Vec K U →ₗ[K] DirectGrowth.ExtendField.Vec K U where
  toFun x l := ∑ j, x (Fin.castLE ht j) * b j l
  map_add' := by
    intro x y
    funext l
    simp [add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    funext l
    simp [Finset.smul_sum]

theorem post_apply (ht : t ≤ 12) (b : Fin t → Fin 12 → A K U) (x : DirectGrowth.ExtendField.Vec K U) (l : Fin 12) :
    post ht b x l = ∑ j, x (Fin.castLE ht j) * b j l := rfl

theorem post_smul (ht : t ≤ 12) (b : Fin t → Fin 12 → A K U) (a : A K U) (x : DirectGrowth.ExtendField.Vec K U) :
    post ht b (a • x) = a • post ht b x := by
  funext l
  simp [post_apply,Finset.mul_sum,mul_assoc]

theorem post_row (ht : t ≤ 12) (b : Fin t → Fin 12 → A K U)
    {n : ℕ} {x : DirectGrowth.ExtendField.Vec K U} (hx : x ∈ rows K U n) : post ht b x ∈ rows K U n := by
  intro l _
  rw [post_apply]
  exact Submodule.sum_mem _ fun j _ => mul_mem_right K U _ _ _ (hx _ trivial)

variable {S : Type} [Ring S] {W : ℕ → AddSubgroup S}

def postFox (ht : t ≤ 12) (b : Fin t → Fin 12 → A K U)
    (D : Fox W (fun n => (rows K U (n+1)).toAddSubgroup) (A K U)) :
    Fox W (fun n => (rows K U (n+1)).toAddSubgroup) (A K U) where
  ev := D.ev
  d := (post ht b).toAddMonoidHom.comp D.d
  mul a c hc := by
    change post ht b (D.d (a*c)) = D.ev a • post ht b (D.d c)
    rw [D.mul _ _ hc,post_smul]
  order n a ha := post_row ht b (D.order n a ha)

theorem postFox_apply (ht : t ≤ 12) (b : Fin t → Fin 12 → A K U)
    (D : Fox W (fun n => (rows K U (n+1)).toAddSubgroup) (A K U)) (a : S) :
    (postFox ht b D).d a = post ht b (D.d a) := rfl

theorem post_chart (ht : t ≤ 12) (b : Fin t → Fin 12 → A K U)
    {D : Fox W (fun n => (rows K U (n+1)).toAddSubgroup) (A K U)}
    {x : ℕ → S} {u : S} {L f : ℕ}
    (p : DirectCode.Chart D (fun n => (power K U n).toAddSubgroup) x u L f) :
    DirectCode.Chart (postFox ht b D) (fun n => (power K U n).toAddSubgroup) x u L f :=
  ⟨p.weight,p.image,p.large,p.dyad,p.unit,p.first,p.twist,p.vanish⟩

def first (ht : t ≤ 12)
    (D : Fox W (fun n => (rows K U (n+1)).toAddSubgroup) (A K U)) (x : Fin t → S)
    (i j : Fin t) := D.d (x i) (Fin.castLE ht j)

theorem normalize [Finite U] [CharP K 2] (hU : IsPGroup 2 U) (ht : t ≤ 12)
    (D : Fox W (fun n => (rows K U (n+1)).toAddSubgroup) (A K U)) (x : Fin t → S)
    (ha : IsUnit (augmentationMatrix (first ht D x))) :
    ∃ b : Fin t → Fin 12 → A K U, ∀ i,
      (postFox ht b D).d (x i) = Pi.single (Fin.castLE ht i) 1 := by
  obtain ⟨b,hb⟩ := inverse hU (first ht D x) ha
  refine ⟨b,fun i => ?_⟩
  funext l
  rw [postFox_apply,post_apply,Pi.single_apply]
  simpa only [first,Fin.ext_iff,Fin.val_castLE] using hb i l

end
end UnitDistance.BinaryTower.CoinFive.Change
