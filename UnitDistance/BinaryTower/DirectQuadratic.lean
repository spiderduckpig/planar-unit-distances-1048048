module

public import UnitDistance.BinaryTower.DirectPID
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Norm.Transitivity

@[expose] public section

/-! A quadratic extension of the degree-nine field with relative discriminant dividing the norm-343 prime. -/
namespace UnitDistance.BinaryTower.Direct
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open Polynomial NumberField
noncomputable section

theorem delta_eq {R : Type*} [CommRing R] (x : R) : delta.ev x = 1-4*m.ev x := by
  simp [delta,m,V.ev]
  ring

theorem norm_D : Algebra.norm ℚ (delta.ev theta) = -343 := by
  have h := congrArg (fun z : ℤ => (z:ℚ)) norm_delta
  change (Algebra.norm ℤ (delta.ev root) : ℚ) = _ at h
  rw [Algebra.coe_norm_int] at h
  change Algebra.norm ℚ (algebraMap (𝓞 A) A (delta.ev root)) = _ at h
  rw [V.map_ev] at h
  exact h

theorem delta_nonsquare (x : A) : x^2 ≠ delta.ev theta := by
  intro h
  have h₀ := norm_D
  rw [← h,map_pow] at h₀
  have ht := sq_nonneg (Algebra.norm ℚ x)
  linarith

def quad {R : Type*} [CommRing R] (a : R) : R[X] := X^2 - X + C a

theorem monic_quad {R : Type*} [CommRing R] [Nontrivial R] (a : R) : (quad a).Monic := by
  unfold quad
  monicity!

abbrev rel := quad (m.ev theta)
theorem degree_rel : rel.natDegree = 2 := by
  unfold rel quad
  compute_degree!

theorem no_root (x : A) : x^2-x+m.ev theta ≠ 0 := by
  intro h
  apply delta_nonsquare (2*x-1)
  rw [delta_eq]
  linear_combination 4*h

theorem rel_irreducible : Irreducible rel := by
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [degree_rel]; decide)
  intro x h
  exact no_root x (by simpa [IsRoot,rel,quad] using h)

instance rel_irred : Fact (Irreducible rel) := ⟨rel_irreducible⟩

abbrev B := AdjoinRoot rel
def eta : B := AdjoinRoot.root rel
def relativeBasis := AdjoinRoot.powerBasis rel_irreducible.ne_zero

instance finiteB : Module.Finite A B := Module.Finite.of_basis relativeBasis.basis

instance nfB : NumberField B := NumberField.of_module_finite A B

theorem degree_relB : Module.finrank A B = 2 := relativeBasis.finrank.trans degree_rel

instance quadB : Algebra.IsQuadraticExtension A B where
  finrank_eq_two' := degree_relB

theorem degree_B : Module.finrank ℚ B = 18 := by
  rw [← Module.finrank_mul_finrank ℚ A B,degree_A,degree_relB]

theorem eta_equation : eta^2 - eta + algebraMap A B (m.ev theta) = 0 := by
  have h : aeval eta rel = 0 := by
    change aeval (AdjoinRoot.root rel) rel = 0
    rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]
  simpa [rel,quad] using h

theorem sqrt_delta : (2*eta-1)^2 = algebraMap A B (delta.ev theta) := by
  rw [delta_eq,map_sub,map_one,map_mul,map_ofNat]
  linear_combination 4*eta_equation

end

end UnitDistance.BinaryTower.Direct
