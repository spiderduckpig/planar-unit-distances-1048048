module

public import UnitDistance.MixedTower.Relations.Descent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
set_option maxHeartbeats 1500000

/-!
# The quadratic norm detected by a character on a stabilizer

If conjugation changes the value of the character at σ, then σ
moves a square root of a norm from the quadratic field. This gives
a symmetric test for the obstruction to a central lift.
-/

noncomputable section
namespace UnitDistance.MixedTower.Relations

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
  [CharZero Ω] {u : K} {r : Ω}

theorem two_conjugates (hr : r^2 = algebraMap K Ω u) (hr0 : r ≠ 0)
    (τ : Gal(Ω/K)) (hτ : τ r = -r)
    (w : Ω) (hw : ∀ g : Gal(Ω/K), g r = r → g w = w) :
    ∃ a b : K, w = algebraMap K Ω a + algebraMap K Ω b * r ∧
      τ w = algebraMap K Ω a - algebraMap K Ω b * r := by
  have pos (g : Gal(Ω/K)) (hg : g r = r) : g (τ w) = τ w := by
    have hp : (τ⁻¹ * (g * τ)) r = r := by
      change τ.symm (g (τ r)) = r
      rw [τ.symm_apply_eq, hτ, map_neg, hg]
    exact τ.symm_apply_eq.mp (hw _ hp)
  have neg (g : Gal(Ω/K)) (hg : g r = -r) : g w = τ w ∧ g (τ w) = w := by
    have hp : (τ⁻¹ * g) r = r := τ.symm_apply_eq.mpr (hg.trans hτ.symm)
    exact ⟨τ.symm_apply_eq.mp (hw _ hp), hw (g * τ) (by
      rw [AlgEquiv.mul_apply, hτ, map_neg, hg, neg_neg])⟩
  have alt (g : Gal(Ω/K)) : g r = r ∨ g r = -r := by
    rw [← sq_eq_sq_iff_eq_or_eq_neg, ← map_pow, hr, g.commutes]
  obtain ⟨a,ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (K := Ω)
    ((w + τ w)/2)).mpr (by
      intro g
      rw [map_div₀,map_add,map_ofNat]
      rcases alt g with hg | hg
      · rw [hw g hg,pos g hg]
      · rw [(neg g hg).1,(neg g hg).2,add_comm])
  obtain ⟨b,hb⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (K := Ω)
    ((w - τ w)/(2*r))).mpr (by
      intro g
      rw [map_div₀,map_sub,map_mul,map_ofNat]
      rcases alt g with hg | hg
      · rw [hw g hg,pos g hg,hg]
      · rw [(neg g hg).1,(neg g hg).2,hg,mul_neg,div_neg,← neg_div,neg_sub])
  refine ⟨a,b,?_⟩
  rw [ha,hb]
  constructor <;> field_simp <;> ring

theorem moved_norm (hr : r^2 = algebraMap K Ω u) (hr0 : r ≠ 0)
    (τ σ : Gal(Ω/K)) (hτ : τ r = -r) (hσ : σ r = r)
    (χ : Gal(Ω/K) → ZMod 2) (hc : Continuous χ)
    (hadd : ∀ g h : Gal(Ω/K), g r = r → h r = r → χ (g*h) = χ g + χ h)
    (hne : χ σ ≠ χ (τ⁻¹ * (σ * τ))) :
    ∃ (y : Ω) (a b : K), b ≠ 0 ∧ y^2 = algebraMap K Ω (a^2-u*b^2) ∧ σ y ≠ y := by
  let g := τ⁻¹ * (σ * τ)
  have hg : g r = r := by
    change τ.symm (σ (τ r)) = r
    rw [τ.symm_apply_eq,hτ,map_neg,hσ]
  change χ σ ≠ χ g at hne
  have hn : ∃ g : Gal(Ω/K), g r = r ∧ χ g ≠ 0 := by
    by_cases h : χ σ = 0
    · exact ⟨g,hg,fun he => hne (h.trans he.symm)⟩
    · exact ⟨σ,hσ,h⟩
  obtain ⟨t,ht,hact⟩ := sign_eigenvector r χ hc hadd hn
  have hwt : ∀ s : Gal(Ω/K), s r = r → s (t^2) = t^2 := by
    intro s hs
    rw [map_pow,hact s hs]
    split <;> ring
  obtain ⟨a,b,ha,hb⟩ := two_conjugates hr hr0 τ hτ _ hwt
  have hs : σ (t * τ t) = -(t * τ t) := by
    have he : σ (τ t) = τ (g t) := by
      change σ (τ t) = τ (τ.symm (σ (τ t)))
      rw [τ.apply_symm_apply]
    rw [map_mul,he,hact σ hσ,hact g hg]
    have hin := (by decide +kernel : ∀ i j : ZMod 2, i ≠ j →
      i = 0 ∧ j ≠ 0 ∨ i ≠ 0 ∧ j = 0) _ _ hne
    rcases hin with ⟨h,k⟩ | ⟨h,k⟩
    · rw [ite_eq_left h,ite_eq_right k,map_neg,mul_neg]
    · rw [ite_eq_right h,ite_eq_left k,neg_mul]
  have hm : σ (t * τ t) ≠ t * τ t := by
    rw [hs, ne_eq, neg_eq_self]
    exact mul_ne_zero ht ((map_ne_zero_iff τ τ.injective).mpr ht)
  have hy : (t * τ t)^2 = algebraMap K Ω (a^2-u*b^2) := by
    rw [mul_pow, ← map_pow, hb, ha, map_sub, map_mul, map_pow, map_pow, ← hr]
    ring
  refine ⟨_,a,b,?_,hy,hm⟩
  intro hz
  rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, map_pow] at hy
  apply hm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with he | he
  · rw [he,σ.commutes]
  · rw [he,map_neg,σ.commutes]

end UnitDistance.MixedTower.Relations
