module

public import UnitDistance.BinaryTower.DirectSign
public import UnitDistance.BinaryTower.DirectCount
public import UnitDistance.BinaryTower.RelativeOrbit

@[expose] public section

/-! A product of unit roots fixed by the twisted kernel would force a square in the base. -/
namespace UnitDistance.BinaryTower.ProfileDirect
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open NumberField NumberFieldAnalysis
open scoped Classical
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Involutions ProfileSix
open TenGrowth (k)
open SixGrowth (Character)

variable {B K : Type} [Field B] [NumberField B] [Field K] [NumberField K] [Algebra B K]

theorem descends_square [IsGalois B K] (u : (𝓞 B)ˣ) (z : K)
    (hz : z^2 = algebraMap B K (algebraMap (𝓞 B) B u.val))
    (h : ∀ g : Gal(K/B), g z = z) : IsSquare u := by
  obtain ⟨a,ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed z).mpr h
  have ha' : a^2 = (u.val:B) := (algebraMap B K).injective (by rw [map_pow,ha]; exact hz)
  have hi : IsIntegral ℤ a := IsIntegral.of_pow (n:=2) (by decide)
    (by rw [ha']; exact u.val.property)
  let b : 𝓞 B := ⟨a,hi⟩
  have hb : b*b = u.val := by apply Subtype.ext; exact (sq a).symm.trans ha'
  have hu : IsUnit b := isUnit_of_mul_isUnit_left (y:=b) (hb.symm ▸ u.isUnit)
  exact ⟨hu.unit,Units.ext hb.symm⟩

theorem fixes_mul {x : K} (hs : Signs B x) {c : Gal(K/ℚ)}
    (hc : c*c = 1) (hn : ∀ g, ∃ y, forget B K y = c*forget B K g*c)
    (hk : ∀ g ∈ kernel (forget B K) c, g x = x) (g : Gal(K/B)) :
    g (x * c x) = x * c x := by
  let f := forget B K
  obtain ⟨y,hy⟩ := hn g
  have ht : g⁻¹*y ∈ kernel f c := by
    change f (g⁻¹*y) ∈ Subgroup.closure (orbit f c : Set Gal(K/ℚ))
    have he : f y = c*f g*c := hy
    rw [map_mul,map_inv,he,← mul_assoc,← mul_assoc]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure ((twisted f c).mpr ⟨g,rfl⟩))
      (Subgroup.subset_closure (self f c))
  have he : y x = g x := by
    have ha := hk _ ht
    change g.symm (y x) = x at ha
    exact g.symm_apply_eq.mp ha
  have hv : c (g (c x)) = g x := (congrArg (fun a : Gal(K/ℚ) => a x) hy.symm).trans he
  have hw : g (c x) = c (g x) := by
    have hu := congrArg c hv
    change (c*c) (g (c x)) = _ at hu
    rw [hc] at hu
    exact hu
  rw [map_mul,hw]
  rcases hs g with h|h
  · rw [h]
  rw [h,map_neg,neg_mul_neg]

variable {d : ℕ} (w : Fin d → K) (hs : ∀ i, Signs B (w i)) (hn : ∀ i, w i ≠ 0)

def duals (i : Fin d) : Character Gal(K/B) := character (sign (hs i) (hn i))

theorem parity (g : Gal(K/B)) (s : Finset (Fin d)) :
    g (∏ i ∈ s, w i) =
      if (∑ i ∈ s, (duals w hs hn i).val g) = 0 then ∏ i ∈ s, w i else -(∏ i ∈ s, w i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,map_mul,ih]
    have hbit (b : k) : b = 0 ∨ b = 1 := by revert b; decide +kernel
    rcases hs i g with h|h
    · have hh : (duals w hs hn i).val g = 0 := congrArg Multiplicative.toAdd (sign_fixed (hs i) (hn i) h)
      rw [hh,h,zero_add]
      split <;> simp
    · have hh : (duals w hs hn i).val g = 1 := sign_neg (hs i) (hn i) h
      rcases hbit (∑ j ∈ s, (duals w hs hn j).val g) with he|he <;>
        simp [h,hh,he,show (1:k)+1=0 by decide +kernel]

end

end UnitDistance.BinaryTower.ProfileDirect
