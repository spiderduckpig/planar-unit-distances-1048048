module

public import UnitDistance.BinaryTower.Conjugation

@[expose] public section

/-!
# The reciprocal generator

The degree-24 polynomial has value 1 at 1. This gives a unit that
tests the dyadic inertia in every extension in the construction.
-/
namespace UnitDistance.BinaryTower.ProfileSix
open NumberField NumberFieldAnalysis ComplexEmbedding GaloisConjugation
set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2200000
noncomputable section

def coefficients : List ℤ :=
  [1,-9,44,-151,399,-848,1480,-2143,2585,-2602,2219,-1729,1509,
    -1729,2219,-2602,2585,-2143,1480,-848,399,-151,44,-9,1]

theorem at_one : coefficients.sum = 1 := by decide +kernel

variable {R : Type*} [CommRing R]
def horner (x : R) : List ℤ → R
  | [] => 0
  | a::l => (a:R) + x*horner x l

theorem diff (x : R) (l : List ℤ) : x-1 ∣ horner x l - (l.sum:R) := by
  induction l with
  | nil => simp [horner]
  | cons a l ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨horner x l + u,?_⟩
    rw [horner,List.sum_cons,Int.cast_add]
    linear_combination hu

theorem unit_sub_one {x : R} (h : horner x coefficients = 0) : IsUnit (x-1) := by
  have he := diff x coefficients
  rw [h,at_one,Int.cast_one,zero_sub,dvd_neg] at he
  exact isUnit_of_dvd_one he

structure BaseData (B : Type) [Field B] [NumberField B] extends Marking B where
  y : 𝓞 B
  root : horner y coefficients = 0

variable {B K : Type} [Field B] [NumberField B] [Field K] [NumberField K] [Algebra B K]
    (M : BaseData B) (c : Gal(K/ℚ))

def Reciprocal : Prop := c (algebraMap B K (M.y:B)) * algebraMap B K (M.y:B) = 1

theorem BaseData.unramified [Algebra.IsQuadraticExtension (fixedField K c) K]
    (hc : c ≠ 1) (hi : NegatesI (overFixed c)) (hy : Reciprocal M c) :
    FiniteUnramified (fixedField K c) K := by
  let f := algebraMap (𝓞 B) (𝓞 K)
  refine ProfileSix.unramified (overFixed c) (overFixed_ne hc) hi (f M.y) ?_ ?_
  · apply Subtype.ext
    exact hy
  · simpa only [map_sub,map_one] using (unit_sub_one M.root).map f

end
end UnitDistance.BinaryTower.ProfileSix
