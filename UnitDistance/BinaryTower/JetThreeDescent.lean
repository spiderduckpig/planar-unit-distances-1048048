module

public import UnitDistance.BinaryTower.JetThreeOrbit
public import UnitDistance.BinaryTower.JetThreeRaw

/-! Descend a cubic coefficient through both sides of the translated relations.
The adjacent pairs must also vanish on relations, because either side can
contribute one extra letter. -/

@[expose] public section

namespace UnitDistance.BinaryTower.Presentation.Cycling
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

open scoped TensorProduct Classical
open Slope Slope.Weights Module Finset
noncomputable section

namespace Cubic
open DirectGrowth.Jet (TripleOK)
variable {d H a b c : ℕ} {C : Cut}
local notation "I" => Fin (d+2)

theorem relation_two
    (hst : ∀ j m, label C 3 j m → weight j m < 4 → (j=0 ∧ m=2) ∨ (j=2 ∧ m=7))
    (h : a%(d+1) ≠ b%(d+1)) {z : Free I} (hz : z ∈ constraints d C 3 H) :
    coefficient [idx d a,idx d b] z = 0 := by
  have ht : level X 3 ≤ LinearMap.ker (coefficient [idx d a,idx d b]) :=
    coefficient_zero (by simp)
  rcases hz with hz | ⟨s,j,m,hl,rfl⟩
  · exact ht (down X (by decide : 3 ≤ 3+1) hz)
  by_cases hw : 3 ≤ weight j m
  · exact ht ((down X hw) (scale_depth (orb_weight X H) s hl))
  rcases hst j m hl (by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  case inr => exact (hw (by decide +kernel)).elim
  have hh := LinearMap.mem_ker.mp (ht (atScale_square (orb_weight X H) s 3))
  have he : idx d a ≠ idx d b := fun e => h (congrArg Fin.val e)
  rw [map_sub,Reading.orbit_square _ _ he,sub_zero] at hh
  exact hh

theorem relation_three
    (hst : ∀ j m, label C 3 j m → weight j m < 4 → (j=0 ∧ m=2) ∨ (j=2 ∧ m=7))
    (h : TripleOK (d+1) a b c) {z : Free I} (hz : z ∈ constraints d C 3 H) :
    read3 d a b c z = 0 := by
  have ht : level X 4 ≤ LinearMap.ker (read3 d a b c) := coefficient_zero (by simp)
  rcases hz with hz | ⟨s,j,m,hl,rfl⟩
  · exact ht hz
  by_cases hw : 4 ≤ weight j m
  · exact ht ((down X hw) (scale_depth (orb_weight X H) s hl))
  let : CharP (Free I) 2 := charP_of_injective_algebraMap (algebraMap k (Free I)).injective 2
  rcases hst j m hl (lt_of_not_ge hw) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hh := LinearMap.mem_ker.mp (ht (square_scale ((orb_weight X H).shifted s)))
    rw [map_sub,sub_eq_zero] at hh
    rw [equation,← hh,map_add,map_add]
    simp only [shiftLetters,read_short,read_repeated h (2+s) (3+s) (2+s) (Or.inl rfl),
      read_repeated h (3+s) (2+s) (2+s) (Or.inr rfl),add_zero]
  · have hh := LinearMap.mem_ker.mp (ht (cubic_scale ((orb_weight X H).shifted s)))
    rw [map_sub,sub_eq_zero] at hh
    rw [equation,← hh]
    exact read_forbidden h s

theorem read_ideal
    (hst : ∀ j m, label C 3 j m → weight j m < 4 → (j=0 ∧ m=2) ∨ (j=2 ∧ m=7))
    (h : TripleOK (d+1) a b c) :
    ideal (constraints d C 3 H) ≤ LinearMap.ker (read3 d a b c) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,z,y,hz,rfl⟩
  have hq := all_quad d C H (by decide : 0 < 3) hz
  have h₀ : coefficient [] z = 0 := coefficient_zero (n:=2) (by simp) hq
  have h₁ (i : I) : coefficient [i] z = 0 := coefficient_zero (n:=2) (by simp) hq
  have h₃ := relation_three hst h hz
  unfold read3 at h₃
  change coefficient [idx d a,idx d b,idx d c] (x*z*y) = 0
  rw [product,product,(Reading.product x z).1,(Reading.product x z).2.1,
    (Reading.product x z).2.2,relation_two hst h.1 hz,relation_two hst h.2.2.1 hz,h₃]
  simp [h₀,h₁]

theorem descend (H : ℕ)
    (hst : ∀ j m, label C 3 j m → weight j m < 4 → (j=0 ∧ m=2) ∨ (j=2 ∧ m=7))
    (h : TripleOK (d+1) a b c) :
    ∃ l : D d C 3 H →ₗ[k] k, ∀ i j t,
      l (orbit H (letters d C 3 H) i * orbit H (letters d C 3 H) j *
        orbit H (letters d C 3 H) t) =
        (if a%(d+1) = i%(d+1) then 1 else 0) * (if b%(d+1) = j%(d+1) then 1 else 0) *
        (if c%(d+1) = t%(d+1) then 1 else 0) := by
  obtain ⟨l,hl⟩ := descend_linear _ _ (read_ideal (H:=H) hst h)
  refine ⟨l,fun i j t => ?_⟩
  let p := project (constraints d C 3 H)
  have he (v : ℕ) : orbit H (letters d C 3 H) v = p (orbit H X v) :=
    (congrFun (mapped p.toRingHom X (H:=H)) v).symm
  rw [he,he,he,← map_mul,← map_mul,hl,read_triple]

end Cubic
end

end UnitDistance.BinaryTower.Presentation.Cycling
