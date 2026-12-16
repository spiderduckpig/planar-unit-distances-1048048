module

public import UnitDistance.BinaryTower.CoinFiveCoverLevel
public import UnitDistance.GroupAugmentationCompletedRelations
public import Mathlib.Algebra.CharP.Two

@[expose] public section

/-! Every completed word at level n has all Fox coefficients in Iⁿ.
The induction uses only the binary square rule and continuity of the
finite affine test. -/
namespace UnitDistance.BinaryTower.CoinFive.Cover
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

open GroupAugmentation
set_option backward.isDefEq.respectTransparency false
local notation "k" => ZMod 2
variable {ι : Type} [Fintype ι] {G : Type} [Group G] [Finite G]

theorem derivative_series (s : ι → G) (n : ℕ) {x : CompletedWords ι}
    (hx : x ∈ series (CompletedWords ι) n) (i : ι) :
    completedFoxDerivative G s x i ∈ power k G n := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    rw [series,squares] at hx
    induction hx using Subgroup.closure_induction with
    | mem x h =>
      obtain ⟨y,hy,rfl⟩ := h
      let a := delta k (completedWordEvaluation G s y)
      have ha : a-1 ∈ power k G 1 := by simp [a,power_one]
      have hm := mul_mem_add k G ha (ih hy)
      have hn (z : A k G) : -z = z := by
        rw [← neg_one_smul k z,CharTwo.neg_eq,one_smul]
      rw [sub_mul,one_mul,sub_eq_add_neg,hn,add_comm (a * _),Nat.add_comm] at hm
      change completedFoxDerivative G s (y^2) i ∈ _
      rw [sq,completedFoxDerivative_mul]
      exact hm
    | one => simp
    | mul x y _ _ hx hy =>
      rw [completedFoxDerivative_mul]
      exact (power k G _).add_mem hx (mul_mem_left k G _ _ _ hy)
    | inv x _ hx =>
      rw [completedFoxDerivative_inv]
      exact (power k G _).neg_mem (mul_mem_left k G _ _ _ hx)

theorem derivative_level (s : ι → G) {n : ℕ} {x : CompletedWords ι}
    (hx : x ∈ level (CompletedWords ι) n) :
    completedFoxDerivative G s x ∈ coefficientPower k G n := by
  let S : Set (ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (FoxAffine k G (ι := ι)))) :=
    {a | a.left.toAdd ∈ coefficientPower k G n}
  have hc := (isClosed_discrete S).preimage (completedFoxLift G s).hom.continuous_toFun
  apply closure_minimal _ hc hx
  intro y hy
  change completedFoxDerivative G s y ∈ coefficientPower k G n
  exact fun i _ => derivative_series s n hy i

/-- A parametric coverage lemma. Membership in T is needed only on
the chosen generating relations, which need not be ordinary words. -/
theorem cover_of_factor (s : ι → G) (hs : Subgroup.closure (Set.range s) = ⊤)
    (T : Submodule k (ι → A k G)) (n : ℕ)
    (h : ∀ w : FreeGroup ι, FreeGroup.lift s w = 1 →
      ∃ r y : CompletedWords ι, wordCompletion ι w = r*y ∧
        completedFoxDerivative G s r ∈ T ∧
        completedFoxDerivative G s y ∈ coefficientPower k G n) :
    LinearMap.ker (foxMap k G s) ≤ T ⊔ coefficientPower k G n := by
  rw [foxKernel_eq_span_derivatives k G s hs]
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨r,y,he,hr,hy⟩ := h w hw
  rw [← completedFoxDerivative_word,he]
  refine Submodule.mem_sup.mpr ⟨_,hr,
    fun i => delta k (completedWordEvaluation G s r)*completedFoxDerivative G s y i,
    fun i hi => mul_mem_left k G _ _ _ (hy i hi),?_⟩
  exact funext fun i => (completedFoxDerivative_mul G s r y i).symm

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]

theorem cover (π : CompletedWords ι →ₜ* H) (hπ : Function.Surjective π)
    (q : H →* G) {n : ℕ} (hq : q.ker ≤ level H n)
    (s : ι → G) (hs : Subgroup.closure (Set.range s) = ⊤)
    (he : ∀ w, q (π (wordCompletion ι w)) = FreeGroup.lift s w)
    (T : Submodule k (ι → A k G))
    (hr : ∀ r, π r = 1 → completedFoxDerivative G s r ∈ T) :
    LinearMap.ker (foxMap k G s) ≤ T ⊔ coefficientPower k G n := by
  apply cover_of_factor s hs T n
  intro w hw
  have hu := hq (show π (wordCompletion ι w) ∈ q.ker from (he w).trans hw)
  obtain ⟨y,hy,hy'⟩ := level_lift π hπ hu
  exact ⟨wordCompletion ι w*y⁻¹,y,by simp,hr _ (by rw [map_mul,map_inv,hy',mul_inv_cancel]),
    derivative_level s hy⟩

end
end UnitDistance.BinaryTower.CoinFive.Cover
