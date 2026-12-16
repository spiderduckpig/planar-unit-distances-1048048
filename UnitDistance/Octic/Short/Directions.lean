module

public import UnitDistance.Octic.Short.Dyadic

@[expose] public section
set_option autoImplicit false

/-! The ten directions in a shorter dyadic factor. -/

namespace UnitDistance.Octic.Short

open GroupAugmentation _root_.UnitDistance.Octic.Dyadic

def dyadicWeights : Fin 10 → ℕ := ![1,1,1,1,1,2,2,2,2,2]

namespace Gamma

def gen : Fin 5 → Gamma :=
  ![phi, X (basis 0), X (basis 1), X (basis 2), X (basis 3)]

def direction : Fin 10 → Gamma :=
  ![phi, X (basis 0), X (basis 1), X (basis 2), X (basis 3),
    phi^2, Y (basis 0), Y (basis 1), Y (basis 2), Y (basis 3)]

theorem Y_mem_two (x : V) : Y x ∈ dimensionSubgroup F Gamma 2 := by
  rw [← phi_X]
  exact commutator_mem F Gamma (m := 1) (n := 1) (by simp) (by simp)

theorem phi_sq_mem_two : phi^2 ∈ dimensionSubgroup F Gamma 2 :=
  square_mem F Gamma (n := 1) (by simp)

theorem direction_mem (i : Fin 10) :
    direction i ∈ dimensionSubgroup F Gamma (dyadicWeights i) := by
  fin_cases i <;> first
    | exact phi_sq_mem_two
    | exact Y_mem_two _
    | simp [dyadicWeights]

theorem drop_gen (i : Fin 5) : drop (Dyadic.Gamma.gen i) = gen i := by
  fin_cases i <;> rfl

theorem gen_top : Subgroup.closure (Set.range gen) = ⊤ := by
  have h : Subgroup.closure (Set.range Dyadic.Gamma.gen) ≤
      (Subgroup.closure (Set.range gen)).comap drop := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨i,rfl⟩
    exact Subgroup.subset_closure ⟨i, (drop_gen i).symm⟩
  rw [Dyadic.Gamma.gen_top] at h
  exact top_unique fun g _ => h (show rep g ∈ ⊤ from Subgroup.mem_top _)

def spanFrom (n : ℕ) : Subgroup Gamma :=
  Subgroup.closure {x | ∃ i, n ≤ dyadicWeights i ∧ x = direction i}

theorem span_one : spanFrom 1 = ⊤ := by
  apply top_unique
  rw [← gen_top]
  apply Subgroup.closure_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨i.castLE (by decide), by fin_cases i <;> decide, by fin_cases i <;> rfl⟩

theorem span_two (g : Gamma) (hu : g.u = 0) (hx : g.x = 0) : g ∈ spanFrom 2 := by
  have hY : ∀ y, Y y ∈ spanFrom 2 := by
    have h : ∀ y, Dyadic.Gamma.Y y ∈ (spanFrom 2).comap drop := by
      apply Dyadic.Gamma.Y_all
      intro i
      change Y (basis i) ∈ spanFrom 2
      apply Subgroup.subset_closure
      refine ⟨⟨6+i.val, by omega⟩, ?_, ?_⟩
      · fin_cases i <;> decide
      · fin_cases i <;> rfl
    exact fun y => h y
  have hp : phi^2 ∈ spanFrom 2 := Subgroup.subset_closure ⟨5, by decide, rfl⟩
  rw [decompose g, hu, hx, show X 0 = 1 from rfl, one_mul, linear_factor, ite_eq_left rfl, one_mul]
  apply (spanFrom 2).mul_mem (hY _)
  split <;> first | exact hp | exact (spanFrom 2).one_mem

variable {P : Type} [Group P] (f : Gamma →* P)

/-- Only the first two successive tests are needed. -/
structure Detected : Prop where
  first : ∀ g, f g ∈ dimensionSubgroup F P 2 → g.u = 0 ∧ g.x = 0
  second : ∀ g, g.u = 0 → g.x = 0 → f g ∈ dimensionSubgroup F P 3 → g.v = 0 ∧ g.y = 0

def directions (h : Detected f) : Fox.Directions f dyadicWeights where
  g := direction
  card := card.symm
  positive := by decide +kernel
  mem := direction_mem
  detect n hn g hg := by
    change g ∈ spanFrom n
    by_cases h1 : n = 1
    · rw [h1, span_one]
      exact Subgroup.mem_top _
    obtain ⟨hu, hx⟩ := h.first g (dimensionSubgroup_antitone F P (by omega : 2 ≤ n) hg)
    by_cases h2 : n = 2
    · rw [h2]
      exact span_two g hu hx
    obtain ⟨hv, hy⟩ := h.second g hu hx (dimensionSubgroup_antitone F P (by omega : 3 ≤ n) hg)
    have he : g = 1 := by
      change g = ⟨0,0,0,0⟩
      ext <;> simp [hu,hx,hv,hy]
    rw [he]
    exact (spanFrom n).one_mem

end Gamma
end UnitDistance.Octic.Short
