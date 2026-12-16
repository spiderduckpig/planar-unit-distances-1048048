module

public import UnitDistance.BinaryTower.TransportPush
public import UnitDistance.BinaryTower.StripJetScale

@[expose] public section

/-! For a positive-order Fox equation only the square has a
nonzero first derivative label. Its entire matrix is the outer
product of the translated letter's nine labels. -/
namespace UnitDistance.BinaryTower.Ramification.Compare.Transport
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section


open GroupAugmentation Finset DirectGrowth DirectGrowth.ExtendField
open TenGrowth (k)
open SixGrowth (V Character)
open TameGrowth (read read_zero)
open CoinFive (pull reading reading_zero)
open scoped Classical

variable {U G M : Type} [Group U] [Group G] [Field M] [Algebra k M]

open Slope Slope.Weights Presentation.Cycling
open Presentation (scale_depth label at_least_two weight)
open DirectCode (Fox Chart)

theorem reading_right (c : Character U) {a : A M U} (ha : a ∈ power M U 1)
    (b : A M U) : reading c (a*b) = reading c a * augmentation M U b := by
  have h : b - augmentation M U b • 1 ∈ power M U 1 := by simp [power_one]
  have he := reading_zero c (mul_mem_add M U ha h)
  rw [mul_sub,mul_smul_comm,mul_one,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at he
  exact he.trans (mul_comm _ _)

variable {R : Type} [Ring R] {W : ℕ → AddSubgroup R} {x : ℕ → R} {u : R}
    {D : Fox W (fun n => (rows M U (n+1)).toAddSubgroup) (A M U)}
    {C : Cut} {L f j m : ℕ}
    (q : U →* G) (v : Fin 12 → V G) (c : Fin 9 → Character G)
    (E : Submodule M (Fin 9 → Fin 9 → M)) (idx : Fin 9 → Fin 12)

theorem second_zero (D : Fox W (fun n => (rows M U (n+1)).toAddSubgroup) (A M U))
    {z : R} (hz : z ∈ W 3) (i : Fin 9) (t : Fin 12) :
    reading (pull q (c i)) (D.d z t) = 0 := by
  have hd := D.order 2 z hz
  exact reading_zero _ (hd t trivial)

theorem scale_labels (p : Chart D (fun n => (power M U n).toAddSubgroup) x u L f)
    (hbound : C.firstBound = true)
    (hread : ∀ s, ∀ i, (∑ t : Fin 12, augmentation M U (D.d (x s) t) *
      algebraMap k M (augmentation k G (v t (idx i)))) =
      reading (pull q (c i)) (D.ev (x s)))
    (hsquare : ∀ s, (fun i j => reading (pull q (c i)) (D.ev (x s)) *
      reading (pull q (c j)) (D.ev (x s))) ∈ E)
    (s : ℕ) (hl : label C L j m) :
    (∀ t, D.d (atScale (shiftLetters x s) L j m) t ∈ power M U 1) ∧
    (fun i r => ∑ t : Fin 12, reading (pull q (c i)) (D.d (atScale (shiftLetters x s) L j m) t) *
      algebraMap k M (augmentation k G (v t (idx r)))) ∈ E := by
  have hd := scale_depth p.weight s hl
  refine ⟨fun t => D.order 1 _ (p.weight.anti (at_least_two hl) hd) t trivial,?_⟩
  by_cases hh : 3 ≤ weight j m
  · have he := second_zero q c D (p.weight.anti hh hd)
    simp only [he,zero_mul,sum_const_zero]
    exact E.zero_mem
  obtain ⟨rfl,rfl⟩ := only_square hbound hl (by omega)
  let a := x (L+s)
  have ha : D.ev a ∈ power M U 1 := p.image.letters (L+s)
  have he (i : Fin 9) (t : Fin 12) :
      reading (pull q (c i)) (D.d (atScale (shiftLetters x s) L 0 2) t) =
      reading (pull q (c i)) (D.ev a) * augmentation M U (D.d a t) := by
    have hm := second_zero q c D (atScale_square p.weight s L) i t
    rw [map_sub,Pi.sub_apply,map_sub,sub_eq_zero,D.mul _ _ (p.weight.letters _)] at hm
    exact hm.trans (reading_right _ ha _)
  simp only [he,a,mul_assoc,← mul_sum,hread]
  exact hsquare (L+s)


theorem push_scale_labels (p : Chart D (fun n => (power M U n).toAddSubgroup) x u L f)
    (hbound : C.firstBound = true)
    (hread : ∀ s, ∀ i, (∑ t : Fin 12, augmentation M U (D.d (x s) t) *
      algebraMap k M (augmentation k G (v t (idx i)))) =
      reading (pull q (c i)) (D.ev (x s)))
    (hsquare : ∀ s, (fun i j => reading (pull q (c i)) (D.ev (x s)) *
      reading (pull q (c j)) (D.ev (x s))) ∈ E)
    {b : ℕ → Vec M U} {J : Finset ℕ}
    (hb : ∀ l ∈ J, ∃ s j m, label C L j m ∧ b l = D.d (atScale (shiftLetters x s) L j m)) :
    ∀ w ∈ push q v (binaryRows b J),
      (fun i j => algebraMap k M (augmentation k G ((c i).D (w (idx j))))) ∈ E := by
  have h (l : ℕ) (hl : l ∈ J) : (∀ t, b l t ∈ power M U 1) ∧
      labelMatrix q v c idx (b l) ∈ E := by
    obtain ⟨s,j,m,hm,he⟩ := hb l hl
    rw [he]
    exact scale_labels q v c E idx p hbound hread hsquare s hm
  exact push_labels q v b J c E idx (fun l hl => (h l hl).1) (fun l hl => (h l hl).2)


end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
