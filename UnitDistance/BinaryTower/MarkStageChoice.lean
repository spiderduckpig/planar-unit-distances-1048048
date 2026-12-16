module

public import UnitDistance.BinaryTower.MarkStageLetters

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

/-! A strict subgroup loses at least half the classes. Each chosen
automorphism can therefore reduce the number of remaining tests by one. -/

noncomputable section

open scoped Classical
namespace UnitDistance.BinaryTower.ProfileDirect.MarkStage
namespace Letters

variable {K : Type} [Field K] [CharZero K]
local notation "Ω" => AlgebraicClosure K
local notation "G" => Gal(Ω/K)

theorem half {A : Type} [Group A] [Finite A] {T H : Subgroup A} (h : T ≤ H)
    {q : A} (hx : q ∈ H) (hy : q ∉ T) {n : ℕ} (hc : Nat.card H ≤ 2^(n+1)) :
    Nat.card T ≤ 2^n := by
  have hlt : Nat.card T < Nat.card H := by
    let _ := Fintype.ofFinite T
    let _ := Fintype.ofFinite H
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    apply Fintype.card_lt_of_injective_not_surjective (Subgroup.inclusion h)
      (Subgroup.inclusion_injective h)
    intro hs
    obtain ⟨t,ht⟩ := hs ⟨q,hx⟩
    have he : t.val = q := congrArg Subtype.val ht
    exact hy (he ▸ t.property)
  obtain ⟨k,hk⟩ := Subgroup.card_dvd_of_le h
  have hk2 : 2 ≤ k := by
    by_contra! hn
    interval_cases k <;> simp_all
  have hle := Nat.mul_le_mul_left (Nat.card T) hk2
  rw [pow_succ] at hc
  omega

variable [Finite (classes K)]

theorem select (n : ℕ) (H : Subgroup (classes K)) (hc : Nat.card H ≤ 2^n) :
    ∃ x : Fin n → G, ∀ q ∈ H, (∀ i, q ∈ hidden (x i)) → q = 1 := by
  induction n generalizing H with
  | zero =>
    refine ⟨Fin.elim0,fun q hq _ => ?_⟩
    have h1 : Nat.card H = 1 := Nat.le_antisymm (by simpa using hc) Nat.card_pos
    have : Subsingleton H := (Nat.card_eq_one_iff_unique.mp h1).1
    exact congrArg Subtype.val (Subsingleton.elim (⟨q,hq⟩ : H) 1)
  | succ n ih =>
    by_cases h : ∀ q ∈ H, q = (1 : classes K)
    · exact ⟨fun _ => 1,fun q hq _ => h q hq⟩
    push Not at h
    obtain ⟨q,hq,hne⟩ := h
    obtain ⟨g,hg⟩ := detected q hne
    have hhalf : Nat.card (H ⊓ hidden g : Subgroup (classes K)) ≤ 2^n :=
      half inf_le_left hq (fun hm => hg hm.2) hc
    obtain ⟨x,hx⟩ := ih _ hhalf
    refine ⟨Fin.cons g x, fun r hr hfix => hx r ⟨hr,?_⟩ ?_⟩
    · simpa using hfix 0
    · intro i
      simpa using hfix i.succ

end Letters

end UnitDistance.BinaryTower.ProfileDirect.MarkStage
