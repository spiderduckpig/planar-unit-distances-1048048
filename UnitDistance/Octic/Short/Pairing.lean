module

public import UnitDistance.Octic.Short.Characters

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# A symmetric pairing on local cycles

Apply a diagonal contraction to a Fox cycle, then read it with a second
degree-one form. Interchanging the forms has no effect. This permits
isolating two tame blocks by pairs of characters.
-/

noncomputable section
namespace UnitDistance.Octic.Short
open GroupAugmentation

variable {P : Type} [Group P]
local notation "ε" => augmentation K P

theorem residual (x : R P) : x - ε x • (1 : R P) ∈ Fil P 1 := by
  rw [Fil,power_one,LinearMap.mem_ker]
  change ε _ = 0
  simp

namespace Probe

variable (p q : Probe P 1) {x y : R P}

theorem mul_l (hx : x ∈ Fil P 1) (y : R P) : p.φ (x*y) = p.φ x * ε y := by
  have h : p.φ (x*(y-ε y • (1 : R P))) = 0 :=
    p.kill (mul_mem_add K P (m := 1) (n := 1) hx (residual y))
  rw [mul_sub,mul_smul_comm,mul_one,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at h
  exact h.trans (mul_comm _ _)

theorem mul_r (x : R P) (hy : y ∈ Fil P 1) : p.φ (x*y) = ε x * p.φ y := by
  have h : p.φ ((x-ε x • (1 : R P))*y) = 0 :=
    p.kill (mul_mem_add K P (m := 1) (n := 1) (residual x) hy)
  rw [sub_mul,smul_mul_assoc,one_mul,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at h
  exact h

theorem on_cong (h : Cong 2 x y) : p.φ x = p.φ y := by
  have hz : p.φ (x-y) = 0 := p.kill h
  rwa [map_sub,sub_eq_zero] at hz

theorem congr_iff : Cong 2 x y ↔ ∀ p : Probe P 1, p.φ x = p.φ y := by
  refine ⟨fun h p => p.on_cong h,fun h => ?_⟩
  by_contra hn
  obtain ⟨f,hf,h1⟩ := Contract.dual_of_notMem (U := Fil P 2) hn
  have he : f x = f y := h ⟨f,hf⟩
  rw [map_sub,he,sub_self] at h1
  exact zero_ne_one h1

theorem aug_op (x : R P) : ε (Contract.op p.φ x) = p.φ x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single g c =>
    have he : MonoidAlgebra.single g c = c • delta K g := by simp [delta]
    simp [he]

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def pair (g : ι → P) : (ι → R P) →ₗ[K] K where
  toFun z := ∑ i, p.φ (z i) * q.φ (letter (g i))
  map_add' x y := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.mul_sum,mul_assoc]

theorem pair_eq (g : ι → P) (z : ι → R P) :
    p.pair q g z = ∑ i, p.φ (z i) * q.φ (letter (g i)) := rfl

theorem pair_comm (g : ι → P) (z : ι → R P)
    (hz : ∀ i, z i ∈ Fil P 1) (h0 : foxMap K P g z = 0) :
    p.pair q g z = q.pair p g z := by
  have h (i : ι) : q.φ (Contract.op p.φ (z i * letter (g i))) =
      p.φ (z i) * q.φ (letter (g i)) + q.φ (z i) * p.φ (letter (g i)) := by
    rw [Contract.translate_top p.φ p.kill _ (letter_one _),map_add,
      q.mul_r _ (letter_one _),p.aug_op,map_smul,smul_eq_mul,q.mul_l (hz i),
      augmentation_delta,mul_one,mul_comm (p.φ (letter _))]
  change (∑ i, z i * letter (g i)) = 0 at h0
  have he := congrArg (fun t => q.φ (Contract.op p.φ t)) h0
  simp only [map_sum,h,Finset.sum_add_distrib,map_zero] at he
  rw [pair_eq,pair_eq]
  exact (eq_neg_of_add_eq_zero_left he).trans (ZMod.neg_eq_self_mod_two _)

theorem eval_word (g : ι → P) (w : FreeGroup ι) :
    p.φ (letter (FreeGroup.lift g w)) =
      ∑ i, ε (foxDerivative K P g w i) * p.φ (letter (g i)) := by
  change p.φ (delta K _ - 1) = _
  rw [← foxDerivative_fundamental]
  change p.φ (∑ i, foxDerivative K P g w i * letter (g i)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => p.mul_r _ (letter_one _)

theorem pair_subst (g : ι → P) (w : κ → FreeGroup ι)
    (z : κ → R P) (hz : ∀ i, z i ∈ Fil P 1) :
    p.pair q g (foxSubstitution K P g w z) =
      p.pair q (fun i => FreeGroup.lift g (w i)) z := by
  rw [pair_eq,pair_eq]
  simp only [foxSubstitution_apply,map_sum,p.mul_l (hz _),q.eval_word,
    Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

end Probe

namespace Blocks

variable {g : Letters → P} {w : Words} [Finite P]
variable (p q : Probe P 1) {z : Rows P}

theorem pair_total (hz : z ∈ source g w 2) (ht : total g w z = 0) :
    ∑ j, p.pair q (gen g w j) (z j) = 0 := by
  have he := congrArg (p.pair q g) ht
  rw [total_eq,map_sum,map_zero] at he
  rw [← he]
  apply Finset.sum_congr rfl
  intro j _
  exact (p.pair_subst q g (w j) (z j) (((mem_succ g w 1 z).mp hz j).1)).symm

theorem pair_local (hz : z ∈ source g w 2) (i : Index) :
    p.pair q (gen g w i) (z i) = q.pair p (gen g w i) (z i) := by
  obtain ⟨hm,h0⟩ := (mem_succ g w 1 z).mp hz i
  exact p.pair_comm q _ _ hm h0

end Blocks
end UnitDistance.Octic.Short
