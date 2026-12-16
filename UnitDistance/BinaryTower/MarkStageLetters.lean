module

public import UnitDistance.MixedTower.Relations.Simultaneous
public import UnitDistance.BinaryTower.DirectFrattini

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

/-! Generate all two-group images with a prescribed first automorphism
by successively halving the subgroup of undetected square classes. -/

noncomputable section

open scoped Classical
namespace UnitDistance.BinaryTower.ProfileDirect.MarkStage
namespace Letters

variable {K : Type} [Field K] [CharZero K]
local notation "Ω" => AlgebraicClosure K
local notation "G" => Gal(Ω/K)
abbrev classes (F : Type) [Field F] := Fˣ ⧸ (powMonoidHom 2 : Fˣ →* Fˣ).range
abbrev p := QuotientGroup.mk' (powMonoidHom 2 : Kˣ →* Kˣ).range

def hidden (g : G) : Subgroup (classes K) where
  carrier := {q | ∃ (a : Kˣ) (z : Ω),
    p a = q ∧ z^2 = algebraMap K Ω (a:K) ∧ g z = z}
  one_mem' := ⟨1,1,map_one _,by simp,map_one g⟩
  mul_mem' := by
    rintro _ _ ⟨a,x,rfl,hx,h⟩ ⟨b,y,rfl,hy,k⟩
    exact ⟨a*b,x*y,map_mul _ _ _,by rw [mul_pow,hx,hy,Units.val_mul,map_mul],
      by rw [map_mul,h,k]⟩
  inv_mem' := by
    rintro _ ⟨a,x,rfl,hx,h⟩
    exact ⟨a⁻¹,x⁻¹,map_inv _ _,by rw [inv_pow,hx,Units.val_inv_eq_inv_val,map_inv₀],
      by rw [map_inv₀,h]⟩

omit [CharZero K] in
theorem hidden_iff (g : G) (a : Kˣ) (z : Ω) (hz : z^2 = algebraMap K Ω (a:K)) :
    p a ∈ hidden g ↔ g z = z := by
  refine ⟨?_,fun h => ⟨a,z,rfl,hz,h⟩⟩
  rintro ⟨b,y,he,hy,hg⟩
  obtain ⟨c,hc⟩ := QuotientGroup.eq.mp he
  change c ^ 2 = b⁻¹ * a at hc
  have ha : b*c^2 = a := by rw [hc,mul_inv_cancel_left]
  have hs : z^2 = (y*algebraMap K Ω (c:K))^2 := by
    rw [hz,← ha,Units.val_mul,Units.val_pow_eq_pow_val,map_mul,map_pow,mul_pow,hy]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h <;> simp only [h,map_neg,map_mul,hg,AlgEquiv.commutes]

theorem detected (q : classes K) (hq : q ≠ 1) : ∃ g : G, q ∉ hidden g := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (powMonoidHom 2 : Kˣ →* Kˣ).range q
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω (a:K)) (by decide : 0 < 2)
  by_contra! h
  have hm : z ∈ IntermediateField.fixedField (⊤ : Subgroup G) :=
    (IntermediateField.mem_fixedField_iff _ _).mpr fun g _ => (hidden_iff g a z hz).mp (h g)
  rw [← IntermediateField.fixingSubgroup_bot,InfiniteGalois.fixedField_fixingSubgroup] at hm
  obtain ⟨x,hx⟩ := IntermediateField.mem_bot.mp hm
  have hx2 : x ^ 2 = (a:K) := (algebraMap K Ω).injective (by rw [map_pow,hx,hz])
  have hne : x ≠ 0 := by
    intro e
    exact a.ne_zero (by rw [← hx2,e]; simp)
  apply hq
  apply (QuotientGroup.eq_one_iff _).mpr
  exact ⟨Units.mk0 x hne,Units.ext hx2⟩

end Letters

end UnitDistance.BinaryTower.ProfileDirect.MarkStage
