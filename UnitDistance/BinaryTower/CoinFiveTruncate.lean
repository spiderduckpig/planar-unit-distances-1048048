module

public import UnitDistance.BinaryTower.CoinFiveFree

@[expose] public section

/-! A truncated tensor algebra without any label equations.
The derivative on this algebra exists once the target power vanishes. -/
namespace UnitDistance.BinaryTower.Presentation.CoinFox
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

open GroupAugmentation
open DirectGrowth.ExtendField (Vec rows)
open DirectCode (Fox)
variable {M V I : Type} [Field M] [Algebra k M] [Group V]

theorem factor {R E : Type} [AddCommGroup R] [Module k R] [AddCommGroup E] [Module k E]
    {F : Type} [AddCommGroup F] [Module k F]
    (q : R →ₗ[k] E) (hq : Function.Surjective q)
    (f : R →ₗ[k] F) (hf : ∀ z, q z = 0 → f z = 0) :
    ∃ g : E →ₗ[k] F, ∀ z, g (q z) = f z := by
  choose s hs using (show ∀ x, ∃ a, q a = x from hq)
  let g := f ∘ s
  have h (z : R) : g (q z) = f z := by
    have he := hf (s (q z) - z) (by rw [map_sub,hs,sub_self])
    rw [map_sub,sub_eq_zero] at he
    exact he
  refine ⟨{ toFun := g, map_add' := ?_, map_smul' := ?_ },h⟩
  · intro x y
    obtain ⟨a,rfl⟩ := hq x
    obtain ⟨b,rfl⟩ := hq y
    rw [← map_add,h,h,h,map_add]
  · intro c x
    obtain ⟨a,rfl⟩ := hq x
    rw [← map_smul,h,h,map_smul]; rfl

abbrev trunc (I : Type) (n : ℕ) : Set (Free I) := ↑(level (X : I → Free I) (n+1))
abbrev Tr (I : Type) (n : ℕ) := AlgebraOf (trunc I n)
abbrev Y (I : Type) (n : ℕ) := gen (trunc I n)
abbrev W (I : Type) (n m : ℕ) := (level (Y I n) m).toAddSubgroup

theorem terminal (I : Type) (n : ℕ) : level (Y I n) (n+1) = ⊥ :=
  truncated _ (n:=n+1) (fun _ h => h)

variable {n : ℕ} (e : Tr I n →ₐ[k] A M V) (v : I → Vec M V)
    (he : ∀ i, e (Y I n i) ∈ power M V 1) (hn : power M V n = ⊥)

include he hn in
theorem exists_delta :
    ∃ f : Tr I n →ₗ[k] Vec M V, ∀ z,
      f (project (trunc I n) z) = raw (e.comp (project (trunc I n))) v z := by
  apply factor (project (trunc I n)).toLinearMap (onto _)
  intro z hz
  have hz' : z ∈ level X (n+1) :=
    ideal_bound (trunc I n) (n:=n+1) (fun _ h => h) ((kernel _).mp hz)
  have hd := raw_order (e.comp (project (trunc I n))) v he n z hz'
  funext j
  have hj := hd j trivial
  rw [Nat.add_sub_cancel,hn] at hj
  exact hj

def delta := (exists_delta e v he hn).choose

theorem delta_project (z : Free I) :
    delta e v he hn (project (trunc I n) z) = raw (e.comp (project (trunc I n))) v z :=
  (exists_delta e v he hn).choose_spec z

theorem delta_Y (i : I) : delta e v he hn (Y I n i) = v i := by
  rw [Y,gen,Function.comp_apply,delta_project,raw_X]

theorem delta_mul (a b : Tr I n) :
    delta e v he hn (a*b) = e a • delta e v he hn b +
      augmentation M V (e b) • delta e v he hn a := by
  obtain ⟨x,rfl⟩ := onto (trunc I n) a
  obtain ⟨y,rfl⟩ := onto (trunc I n) b
  rw [← map_mul,delta_project,delta_project,delta_project]
  exact raw_mul _ _ he x y

theorem delta_order (m : ℕ) (a : Tr I n) (ha : a ∈ W I n (m+1)) :
    delta e v he hn a ∈ rows M V (m+1) := by
  change a ∈ level (project (trunc I n) ∘ X) (m+1) at ha
  rw [← map_level] at ha
  obtain ⟨z,hz,rfl⟩ := ha
  rw [AlgHom.toLinearMap_apply,delta_project]
  exact raw_order _ _ he m z hz

include he in
theorem aug_zero {a : Tr I n} (ha : a ∈ W I n 1) :
    augmentation M V (e a) = 0 := by
  let aug := (augmentation M V).restrictScalars k
  change aug (e a) = 0
  change a ∈ level (Y I n) 1 at ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l,hl,rfl⟩ := ha
    cases l with
    | nil => exact absurd hl (by simp)
    | cons i l =>
      have hz : aug (e (Y I n i)) = 0 := by
        have h := he i
        rw [power_one] at h
        exact h
      rw [cons,map_mul,map_mul,hz,zero_mul]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add,map_add,ha,hb,zero_add]
  | smul c a _ ha => rw [map_smul,map_smul,ha,smul_zero]

def fox : Fox (W I n) (fun m => (rows M V (m+1)).toAddSubgroup) (A M V) where
  ev := e.toRingHom
  d := (delta e v he hn).toAddMonoidHom
  mul a b hb := by
    change delta e v he hn (a*b) = e a • delta e v he hn b
    rw [delta_mul,aug_zero _ he hb,zero_smul,add_zero]
  order := delta_order e v he hn

end
end UnitDistance.BinaryTower.Presentation.CoinFox
