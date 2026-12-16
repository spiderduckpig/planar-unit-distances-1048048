module

public import UnitDistance.Octic.Short.Lifting
public import UnitDistance.Octic.Short.Congruence

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-! # Sparse tuples supported on the two dyadic places and the place at 7 -/

noncomputable section
namespace UnitDistance.Octic.Short.Blocks
open GroupAugmentation

variable {P : Type} [Group P] (g : Letters → P) (w : Words)

abbrev ga := gen g w (dy 0) (1 : Fin 5)
abbrev gb := gen g w (dy 1) (1 : Fin 5)
abbrev gc := gen g w seven (0 : Fin 1)
abbrev gf := gen g w (dy 0) (0 : Fin 5)
abbrev gr := gen g w (dy 1) (0 : Fin 5)

abbrev A₀ := letter (ga g w)
abbrev B₀ := letter (gb g w)
abbrev C₀ := letter (gc g w)
abbrev F₀ := letter (gf g w)
abbrev R₀ := letter (gr g w)

abbrev dA := foxDerivative K P g (w (dy 0) (1 : Fin 5))
abbrev dB := foxDerivative K P g (w (dy 1) (1 : Fin 5))
abbrev dC := foxDerivative K P g (w seven (0 : Fin 1))
abbrev dF := foxDerivative K P g (w (dy 0) (0 : Fin 5))
abbrev dR := foxDerivative K P g (w (dy 1) (0 : Fin 5))

def sparse (x y z u v : R P) : Rows P
  | .inl i => ![![u,x,0,0,0], ![v,y,0,0,0]] i
  | .inr (.inl _) => 0
  | .inr (.inr _) => fun _ => z

theorem total_sparse (x y z u v : R P) (i : Letters) :
    total g w (sparse x y z u v) i =
    x*dA g w i + y*dB g w i + z*dC g w i + (u*dF g w i + v*dR g w i) := by
  rw [total_eq,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [sparse,Pi.add_apply,Finset.sum_apply,foxSubstitution_apply,
    arity,Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_add,add_zero,
    Fin.sum_univ_succ,Fintype.sum_unique,Fin.default_eq_zero,
    Matrix.cons_val_zero,Matrix.cons_val_succ]
  change (u*dF g w i+x*dA g w i) + (v*dR g w i+y*dB g w i) + z*dC g w i = _
  abel

variable [Finite P]

theorem sparse_source (n : ℕ) {x y z u v : R P}
    (hx : x ∈ Fil P n) (hy : y ∈ Fil P n) (hz : z ∈ Fil P n)
    (hu : u ∈ Fil P n) (hv : v ∈ Fil P n)
    (ha : x*A₀ g w + u*F₀ g w = 0)
    (hb : y*B₀ g w + v*R₀ g w = 0) (hc : z*C₀ g w = 0) :
    sparse x y z u v ∈ source g w (n+1) := by
  rw [mem_succ]
  rintro (i | i | ⟨⟩)
  · fin_cases i
    · constructor
      · intro k
        change Fin 5 at k
        fin_cases k <;> first | exact hx | exact hu | exact Submodule.zero_mem _
      · change (∑ i : Fin 5, (![u,x,0,0,0] i) * letter (gen g w (dy 0) i)) = 0
        simpa [Fin.sum_univ_succ] using
          ((add_comm (u*F₀ g w) (x*A₀ g w)).trans ha)
    · constructor
      · intro k
        change Fin 5 at k
        fin_cases k <;> first | exact hy | exact hv | exact Submodule.zero_mem _
      · change (∑ i : Fin 5, (![v,y,0,0,0] i) * letter (gen g w (dy 1) i)) = 0
        simpa [Fin.sum_univ_succ] using
          ((add_comm (v*R₀ g w) (y*B₀ g w)).trans hb)
  · exact ⟨fun _ => Submodule.zero_mem _, map_zero _⟩
  · refine ⟨fun _ => hz, ?_⟩
    change (∑ i : Fin 1, z * letter (gen g w seven i)) = 0
    rw [Fin.sum_univ_one]
    exact hc

theorem sparse_extra (n : ℕ) {x y z u v : R P}
    (hs : sparse x y z u v ∈ source g w (n+1))
    (hxyz : ∀ i, x*dA g w i + y*dB g w i + z*dC g w i ∈ Fil P (n+1))
    (huv : ∀ i, u*dF g w i + v*dR g w i ∈ Fil P (n+1)) :
    sparse x y z u v ∈ extras g w n := by
  refine ⟨⟨hs, ?_⟩,fun _ => Submodule.zero_mem _⟩
  refine ⟨?_,(filtered g w _ ⟨_,hs,rfl⟩).2⟩
  apply (mem_coefficientPower K P (n+1) _).mpr
  intro i
  rw [total_sparse]
  exact Submodule.add_mem _ (hxyz i) (huv i)

end UnitDistance.Octic.Short.Blocks
