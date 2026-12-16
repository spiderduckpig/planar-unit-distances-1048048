module

public import UnitDistance.MixedTower.Groups.Masks


@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-! # Recovery of the second tame projection from two pairings -/

noncomputable section
namespace UnitDistance.MixedTower.Groups.Blocks
open GroupAugmentation Octic.Short
variable {P : Type} [Group P] [Finite P] (g : Letters → P) (w : Words)

structure Relation where
  row : Rows P
  mem : row ∈ source g w 2
  zero : total g w row = 0
  first : row omitted (0 : Fin 2) = letter (gen g w omitted (1 : Fin 2))
  second : row omitted (1 : Fin 2) = letter (gen g w omitted (0 : Fin 2))

variable {g w}
namespace Relation

variable (s : Relation g w) (q : Labels g w)

omit [Finite P] in
theorem omit_pair (r u : ℕ) :
    (q.form r).pair (q.form u) (gen g w omitted) (s.row omitted) =
    val r omitted (1 : Fin 2) * val u omitted (0 : Fin 2) +
    val r omitted (0 : Fin 2) * val u omitted (1 : Fin 2) := by
  rw [Probe.pair_eq]
  change (∑ i : Fin 2, (q.form r).φ (s.row omitted i) *
    (q.form u).φ (letter (gen g w omitted i))) = _
  rw [Fin.sum_univ_two,s.first,s.second,q.read_mask,q.read_mask,q.read_mask,q.read_mask]

theorem isolate {r u : ℕ} (h : separates r u) (k : Fin 2)
    (hk : ∀ i : Fin 2, val u selected i = if i=k then 1 else 0) :
    (q.form r).φ (s.row selected k) =
    val r omitted (1 : Fin 2) * val u omitted (0 : Fin 2) +
    val r omitted (0 : Fin 2) * val u omitted (1 : Fin 2) := by
  let p := q.form r
  let v := q.form u
  let B := fun j => p.pair v (gen g w j) (s.row j)
  have hz : ∑ j ∈ ({selected,omitted} : Finset Index), B j = 0 := by
    rw [Finset.sum_subset (Finset.subset_univ _) (f := B) ?_]
    · exact pair_total p v s.mem s.zero
    intro j _ hj
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
    rcases h j hj.2 hj.1 with hr | hu
    · unfold B p v
      rw [pair_local _ _ s.mem,Probe.pair_eq]
      simp only [q.read_mask,hr,mul_zero,Finset.sum_const_zero]
    · unfold B p v
      rw [Probe.pair_eq]
      simp only [q.read_mask,hu,mul_zero,Finset.sum_const_zero]
  rw [Finset.sum_insert (by decide : selected ∉ ({omitted} : Finset Index)),
    Finset.sum_singleton] at hz
  have he : B selected = (q.form r).φ (s.row selected k) := by
    unfold B p v
    rw [Probe.pair_eq]
    change (∑ i : Fin 2, (q.form r).φ (s.row selected i) *
      (q.form u).φ (letter (gen g w selected i))) = _
    simp only [q.read_mask,hk,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true]
  rw [← he,← s.omit_pair q r u]
  exact (eq_neg_of_add_eq_zero_left hz).trans (ZMod.neg_eq_self_mod_two _)

theorem symmetric (p v : Probe P 1) :
    p.φ (s.row selected (0 : Fin 2)) * v.φ (letter (gen g w selected (0 : Fin 2))) +
    p.φ (s.row selected (1 : Fin 2)) * v.φ (letter (gen g w selected (1 : Fin 2))) =
    v.φ (s.row selected (0 : Fin 2)) * p.φ (letter (gen g w selected (0 : Fin 2))) +
    v.φ (s.row selected (1 : Fin 2)) * p.φ (letter (gen g w selected (1 : Fin 2))) := by
  have h := pair_local p v s.mem selected
  rw [Probe.pair_eq,Probe.pair_eq] at h
  change (∑ i : Fin 2, p.φ (s.row selected i) * v.φ (letter (gen g w selected i))) =
    (∑ i : Fin 2, v.φ (s.row selected i) * p.φ (letter (gen g w selected i))) at h
  rwa [Fin.sum_univ_two,Fin.sum_univ_two] at h

include q in
theorem selected_row :
    Cong 2 (s.row selected (0 : Fin 2)) (letter (gen g w selected (1 : Fin 2))) ∧
    ∃ d : K, Cong 2 (s.row selected (1 : Fin 2))
      (letter (gen g w selected (0 : Fin 2)) + d • letter (gen g w selected (1 : Fin 2))) := by
  have e₁ : (q.form 1585).φ (s.row selected (0 : Fin 2)) = 0 :=
    (s.isolate q sep₁ 0 (by decide +kernel)).trans (by decide +kernel)
  have e₂ : (q.form 1585).φ (s.row selected (1 : Fin 2)) = 1 :=
    (s.isolate q sep₂ 1 (by decide +kernel)).trans (by decide +kernel)
  have a : val 1585 selected (0 : Fin 2) = 1 := by decide +kernel
  have b : val 1585 selected (1 : Fin 2) = 0 := by decide +kernel
  have c : val 1 selected (0 : Fin 2) = 0 := by decide +kernel
  have d : val 1 selected (1 : Fin 2) = 1 := by decide +kernel
  have e₃ : (q.form 1).φ (s.row selected (0 : Fin 2)) = 1 := by
    simpa only [q.read_mask,e₁,e₂,a,b,c,d,mul_zero,mul_one,zero_add,add_zero] using
      s.symmetric (q.form 1) (q.form 1585)
  constructor
  · rw [Probe.congr_iff]
    intro p
    simpa only [q.read_mask,e₁,e₂,a,b,zero_mul,one_mul,mul_zero,mul_one,zero_add,add_zero]
      using s.symmetric p (q.form 1585)
  · refine ⟨(q.form 1).φ (s.row selected (1 : Fin 2)), ?_⟩
    rw [Probe.congr_iff]
    intro p
    simpa only [q.read_mask,e₃,c,d,one_mul,mul_zero,mul_one,zero_add,map_add,map_smul,
      smul_eq_mul] using s.symmetric p (q.form 1)

def multiply : R P →ₗ[K] Rows P where
  toFun x := x • s.row
  map_add' x y := add_smul x y _
  map_smul' a x := smul_assoc a x _

def exactLoss : Exact g w where
  s := q.four
  m := s.multiply
  range n := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨source_smul g w (n := 1) s.mem hx, ?_⟩
    change total g w (x • s.row) = 0
    rw [total_smul,s.zero,smul_zero]
  detect n := by
    intro x hx
    have h : ∀ (t : Fin 3) (k : Fin 2), x * s.row (tame t) k ∈ Fil P (n+2) :=
      fun t k => (mem_coefficientPower K P (n+2) _).mp (hx.2 t) k
    apply q.four.common_mem n hx.1
    have H {y z : R P} (e : Cong 2 y z) (hy : x*y ∈ Fil P (n+2)) :
        x*z ∈ Fil P (n+2) := by
      rw [← sub_sub_cancel (x*y) (x*z)]
      exact (Fil P (n+2)).sub_mem hy (e.ml hx.1)
    intro i
    fin_cases i
    · have a := h 1 1
      change x * s.row omitted (1 : Fin 2) ∈ Fil P (n+2) at a
      rw [s.second] at a
      exact a
    · have a := h 1 0
      change x * s.row omitted (0 : Fin 2) ∈ Fil P (n+2) at a
      rw [s.first] at a
      exact a
    · obtain ⟨d,hd⟩ := (s.selected_row q).2
      have h₀ := H (s.selected_row q).1 (h 2 0)
      have h₁ := H hd (h 2 1)
      rw [mul_add,mul_smul_comm] at h₁
      exact ((Fil P _).add_mem_iff_left ((Fil P _).smul_mem d h₀)).mp h₁
    · exact H (s.selected_row q).1 (h 2 0)

end Relation
end UnitDistance.MixedTower.Groups.Blocks

namespace UnitDistance.MixedTower.Groups.Blocks
open GroupAugmentation Octic.Short

abbrev Other := {j : Index // j ≠ omitted}

variable {P : Type} [Group P] [Finite P] {g : Letters → P} {w : Words}
variable (q : Labels g w)

omit [Finite P] in
include q in
theorem cycle_one (j : Index) (x : Fin (arity j) → R P)
    (hx : foxMap K P (gen g w j) x = 0) (k : Fin (arity j)) : x k ∈ Fil P 1 := by
  rw [Fil,power_one,LinearMap.mem_ker]
  change augmentation K P (x k) = 0
  change ∑ i, x i * letter (gen g w j i) = 0 at hx
  have h := congrArg (q.form (dual j k)).φ hx
  simpa only [map_sum,Probe.mul_r _ _ (letter_one _),q.read_mask,dual_reads,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,map_zero] using h

include q in
theorem single_cycle (j : Index) (x : Fin (arity j) → R P)
    (hx : foxMap K P (gen g w j) x = 0) : Pi.single j x ∈ source g w 2 := by
  apply (mem_succ g w 1 _).mpr
  intro i
  by_cases h : i=j
  · subst i
    rw [Pi.single_eq_same]
    exact ⟨cycle_one q j x hx,hx⟩
  · rw [Pi.single_eq_of_ne h]
    exact ⟨fun _ => Submodule.zero_mem _,map_zero _⟩

omit [Finite P] in
theorem total_single (j : Index) (x : Fin (arity j) → R P) :
    total g w (Pi.single j x) = foxSubstitution K P g (w j) x := by
  rw [total_eq,Finset.sum_eq_single j]
  · rw [Pi.single_eq_same]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb,map_zero]
  · simp

def away (g : Letters → P) (w : Words) : Submodule K (Rows P) :=
  source g w 2 ⊓ (LinearMap.proj omitted).ker

include q in
theorem others_le : (⨆ j : Other, globalFoxBlock P g (w j.val)) ≤
    (away g w).map (total g w) := by
  refine iSup_le fun j => ?_
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨Pi.single j.val x,⟨single_cycle q _ _ hx,?_⟩,total_single _ _⟩
  change (Pi.single j.val x : Rows P) omitted = 0
  rw [Pi.single_eq_of_ne (Ne.symm j.property)]

include q in
theorem relation_of_common (x : Fin 2 → R P)
    (hx : foxMap K P (gen g w omitted) x = 0)
    (x₀ : x 0 = letter (gen g w omitted (1 : Fin 2)))
    (x₁ : x 1 = letter (gen g w omitted (0 : Fin 2)))
    (hc : foxSubstitution K P g (w omitted) x ∈
      ⨆ j : Other, globalFoxBlock P g (w j.val)) :
    Nonempty (Relation g w) := by
  obtain ⟨y,hy,h⟩ := others_le q hc
  have he : y omitted = 0 := hy.2
  refine ⟨⟨y + Pi.single omitted x,
    Submodule.add_mem _ hy.1 (single_cycle q omitted x hx),?_,?_,?_⟩⟩
  · rw [map_add,total_single,← h]
    exact funext fun i => doubled _
  · rw [Pi.add_apply,he,zero_add,Pi.single_eq_same]
    exact x₀
  · rw [Pi.add_apply,he,zero_add,Pi.single_eq_same]
    exact x₁

end UnitDistance.MixedTower.Groups.Blocks
