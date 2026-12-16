module

public import UnitDistance.BinaryTower.DirectSign
public import UnitDistance.BinaryTower.DirectLayers

@[expose] public section

/-! The product of the two imaginary radicals is fixed by every conjugate of c. The i character descends and sees an involution. -/
namespace UnitDistance.BinaryTower.ProfileDirect
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open NumberField NumberFieldAnalysis NumberField.ComplexEmbedding
open scoped Classical
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Direct (B)
open Involutions
open ProfileSix (forget Doubled)
open DirectGrowth

variable {K : Type} [Field K] [NumberField K] [Algebra B K]
  {c : Gal(K/ℚ)} {φ : K →+* ℂ}

theorem fixes_product {y : K} (hs : Signs B y) (hc : c y = y)
    {g : Gal(K/B)} (h : g ∈ kernel (forget B K) c) : g y = y := by
  change forget B K g ∈ Subgroup.closure (orbit (forget B K) c : Set Gal(K/ℚ)) at h
  suffices ∀ a ∈ Subgroup.closure (orbit (forget B K) c : Set Gal(K/ℚ)), a y = y from
    this _ h
  intro a ha
  induction ha using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨u,rfl⟩ := (twisted _ _).mp ha
    change u.symm (c (u y)) = y
    have he : c (u y) = u y := by
      rcases hs u with h|h <;> rw [h] <;> simp [hc]
    rw [he,AlgEquiv.symm_apply_apply]
  | one => rfl
  | mul a b _ _ ha hb =>
    change a (b y) = y
    rw [hb,ha]
  | inv a _ ha =>
    change a.symm y = y
    exact a.symm_apply_eq.mpr ha.symm

theorem kernel_fixes_i (hr : Restricts c) (hc : IsConj φ c)
    {x : K} (hx : x^2 = -1) {g : Gal(K/B)} (hg : g ∈ kernel (forget B K) c) : g x = x := by
  let r := algebraMap B K Direct.radical
  have aux {R S : Type} [Field R] [Field S] [Algebra R S] :
      Function.Injective (algebraMap R S) := (algebraMap R S).injective
  have hn : r ≠ 0 := by
    intro h
    have hb : Direct.radical = 0 :=
      aux (R:=B) (S:=K) (h.trans (map_zero _).symm)
    apply Direct.j_eta_ne
    rw [Direct.j_eta]
    unfold Direct.radical at hb
    linear_combination -hb
  have hsy : Signs B (r*x) := by
    intro u
    have he : u r = r := u.commutes _
    rw [map_mul,he]
    rcases signs_i (B:=B) hx u with h|h
    · exact .inl (by rw [h])
    exact .inr (by rw [h,mul_neg])
  have hy : c (r*x) = r*x := by
    unfold r
    rw [map_mul,hr,Direct.flips,map_neg,ProfileSix.negates_i hc x hx,neg_mul_neg]
  have he := fixes_product hsy hy hg
  rw [map_mul,show g r = r from g.commutes _] at he
  exact mul_left_cancel₀ hn he

theorem visible [IsGalois B K] (hr : Restricts c) (hc : IsConj φ c)
    {x : K} (hx : x^2 = -1) (hm : Doubled K (marks 0))
    (hd : quotientLayer (forget B K) c 1 ≤ 5) :
    letI := normal (forget B K) c
    Recurs (Gal(K/B) ⧸ kernel (forget B K) c) := by
  let N := kernel (forget B K) c
  let _ : N.Normal := normal _ _
  let _ := Fintype.ofFinite (Gal(K/B) ⧸ N)
  have hn : x ≠ 0 := by intro h; simp [h] at hx
  let χ := sign (signs_i (B:=B) hx) hn
  have hχ : N ≤ χ.ker := fun g h => sign_fixed _ _ (kernel_fixes_i hr hc hx h)
  let ψ := QuotientGroup.lift N χ hχ
  obtain ⟨g,hg,he⟩ := frob (norm_marks 0) hm hx
  let q := QuotientGroup.mk' N
  apply DirectGrowth.marked hd (q g) (by rw [← map_mul,hg,map_one]) (character ψ)
  change (χ g).toAdd = 1
  exact sign_neg _ _ he

end

end UnitDistance.BinaryTower.ProfileDirect
