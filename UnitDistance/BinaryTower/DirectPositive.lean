module

public import UnitDistance.BinaryTower.DirectLift

@[expose] public section

/-! An elementary norm obstruction at the real place and the resulting integral norm witnesses. -/
namespace UnitDistance.BinaryTower.Direct
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open NumberField Polynomial
noncomputable section

theorem j_apply (x : B) : j (j x) = x := by
  change (j*j) x = _
  rw [j_mul_j]
  rfl

theorem descends (x : B) (h : j x = x) : ∃ a : A, algebraMap A B a = x := by
  apply (IsGalois.mem_range_algebraMap_iff_fixed (F:=A) x).mpr
  intro σ
  rcases RelativeUnits.automorphism_eq_one_or (F:=A) (K:=B) j j_ne σ with rfl|rfl
  · rfl
  · exact h

def radical := 2*eta-1

theorem flips : j radical = -radical := by
  unfold radical
  rw [map_sub,map_mul,map_ofNat,j_eta,map_one]
  ring

theorem rad_sq : radical^2 = algebraMap A B (delta.ev theta) := sqrt_delta

theorem minus_not_norm (x : B) : Algebra.norm A x ≠ -1 := by
  intro h
  have hn := norm_product x
  rw [h,map_neg,map_one] at hn
  obtain ⟨s,hs⟩ := descends (x+j x) (by rw [map_add,j_apply,add_comm])
  obtain ⟨t,ht⟩ := descends (radical*(x-j x)) (by
    rw [map_mul,flips,map_sub,j_apply]
    ring)
  have hh : t^2 = delta.ev theta*(s^2+4) := by
    apply (algebraMap A B).injective
    rw [map_pow,ht,map_mul,map_add,map_pow,hs,map_ofNat,mul_pow,rad_sq]
    linear_combination 4 * algebraMap A B (delta.ev theta)*hn
  classical
  have hp : 0 < InfinitePlace.nrRealPlaces A := by rw [signature_A.1]; decide
  obtain ⟨⟨w,hw⟩⟩ := Fintype.card_pos_iff.mp hp
  let f := InfinitePlace.embedding_of_isReal hw
  have hr := congrArg f hh
  rw [map_pow,map_mul,map_add,map_pow,map_ofNat] at hr
  exact (sq_nonneg (f t)).not_gt (hr.trans_lt
    (mul_neg_of_neg_of_pos (real_delta f) (by positivity)))

theorem down_field (u : (𝓞 B)ˣ) :
    algebraMap (𝓞 A) A (down u).val = Algebra.norm A (algebraMap (𝓞 B) B u.val) := rfl

/-- Collapse the positive unit obstruction without computing a regulator. -/
theorem integral_norm {u : (𝓞 A)ˣ} {x : B}
    (hx : Algebra.norm A x = algebraMap (𝓞 A) A u.val) : ∃ v, down v = u := by
  obtain ⟨s,z,hz⟩ := Square.repA u
  by_cases h : (0 : Fin 5) ∈ s
  · obtain ⟨v,hv⟩ := down_product (s.erase 0) (Finset.notMem_erase _ _)
    let y := up z * v
    have he : u = -(down y) := by
      rw [hz,← Finset.mul_prod_erase _ _ h,unit_zero]
      change _ = -down (up z*v)
      rw [map_mul,down_up,hv,neg_mul,one_mul,mul_neg]
    have ht : Algebra.norm A x = -Algebra.norm A (algebraMap (𝓞 B) B y.val) := by
      rw [hx,he,Units.val_neg,map_neg,down_field]
    apply (minus_not_norm (x * algebraMap (𝓞 B) B (y⁻¹).val) _).elim
    rw [map_mul,ht,neg_mul,← map_mul,← map_mul,Units.mul_inv,map_one,map_one]

  obtain ⟨v,hv⟩ := down_product s h
  exact ⟨up z * v,by rw [map_mul,down_up,hv,← hz]⟩

end

end UnitDistance.BinaryTower.Direct
