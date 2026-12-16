module

public import UnitDistance.BinaryTower.DirectPairTest
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
/-! The six tested coordinate columns are independent. This form of
the statement supplies triangular dual tests for an actual Fox row. -/
namespace UnitDistance.BinaryTower.Direct.PairTest
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option backward.isDefEq.respectTransparency false
noncomputable section

abbrev Vec := Fin 6 → ZMod 2
abbrev Functional := Vec →ₗ[ZMod 2] ZMod 2

def take (v : Fin 9 → ZMod 2) : Vec := ![v 1,v 2,v 3,v 4,v 5,v 6]

def flag (c : ZMod 2) : Bool := decide (c = 1)

theorem flag_mul (c a : ZMod 2) : c*a = if flag c then a else 0 :=
  (show ∀ z : ZMod 2, ∀ b : ZMod 2, z*b = if flag z then b else 0 by decide +kernel) c a

def mask (f : Functional) (j : Fin 6) := flag (f (Pi.single j 1))

theorem expand (f : Functional) (v : Vec) :
    f v = ∑ j : Fin 6, f (Pi.single j 1) * v j := by
  have he : ∑ j : Fin 6, v j • (Pi.single j 1 : Vec) = v := by
    funext i
    rw [Finset.sum_apply,Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne (Ne.symm hji)]
    · simp
  conv => lhs; rw [← he,map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul,smul_eq_mul,mul_comm]

theorem expand_take (f : Functional) (v : Fin 9 → ZMod 2) :
    f (take v) = select (mask f 0) (mask f 1) (mask f 2) (mask f 3) (mask f 4) (mask f 5) v := by
  rw [expand,Fin.sum_univ_six]
  simp only [flag_mul]
  rfl

theorem any_flag (f : Functional) (hf : f ≠ 0) :
    (mask f 0 || mask f 1 || mask f 2 || mask f 3 || mask f 4 || mask f 5) = true := by
  by_contra h
  have h' : ((((mask f 0 ≠ true ∧ mask f 1 ≠ true) ∧ mask f 2 ≠ true) ∧
      mask f 3 ≠ true) ∧ mask f 4 ≠ true) ∧ mask f 5 ≠ true := by
    simpa only [Bool.or_eq_true,not_or] using h
  apply hf
  apply LinearMap.ext
  intro v
  rw [expand,Fin.sum_univ_six]
  change _ = (0 : ZMod 2)
  unfold mask at h'
  obtain ⟨⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := h'
  simp only [flag_mul,if_neg h₀,if_neg h₁,if_neg h₂,if_neg h₃,if_neg h₄,if_neg h₅,add_zero]

theorem full {F : Type*} [Field F] {x y : F}
    (hx : H x = 0) (hy : y^2-y+m.ev x = 0)
    (hp : ((2:ℕ):F)=0) (hd : dyad4.ev x = 0)
    (u : F →+ ZMod 2) (hu : entry x y u 5 5 = 1) :
    Submodule.span (ZMod 2) (Set.range (fun i => take (entry x y u i))) = ⊤ := by
  by_contra h
  obtain ⟨f,hf,hk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
  obtain ⟨i,hi⟩ := detect hx hy hp hd u hu _ _ _ _ _ _ (any_flag f hf)
  rw [← expand_take] at hi
  have he : f (take (entry x y u i)) = 0 := hk (Submodule.subset_span ⟨i,rfl⟩)
  exact one_ne_zero (hi.symm.trans he)

end
end UnitDistance.BinaryTower.Direct.PairTest
