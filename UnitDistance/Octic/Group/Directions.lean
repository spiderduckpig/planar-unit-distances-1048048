module

public import UnitDistance.Octic.Group.Dyadic
public import UnitDistance.Octic.Group.Obstruction

@[expose] public section
set_option autoImplicit false

/-! The fourteen directions in the two dyadic factors. -/

namespace UnitDistance.Octic.Dyadic.Gamma

open GroupAugmentation

def gen : Fin 5 → Gamma :=
  ![phi, X (basis 0), X (basis 1), X (basis 2), X (basis 3)]

def direction : Fin 14 → Gamma :=
  ![phi, X (basis 0), X (basis 1), X (basis 2), X (basis 3),
    phi^2, Y (basis 0), Y (basis 1), Y (basis 2), Y (basis 3),
    Z (basis 0), Z (basis 1), Z (basis 2), Z (basis 3)]

theorem Y_mem_two (x : V) : Y x ∈ dimensionSubgroup F Gamma 2 := by
  rw [← phi_X]
  exact commutator_mem F Gamma (m := 1) (n := 1) (by simp) (by simp)

theorem Z_mem_three (x : V) : Z x ∈ dimensionSubgroup F Gamma 3 := by
  rw [← phi_Y]
  exact commutator_mem F Gamma (m := 1) (n := 2) (by simp) (Y_mem_two x)

theorem phi_sq_mem_two : phi^2 ∈ dimensionSubgroup F Gamma 2 :=
  square_mem F Gamma (n := 1) (by simp)

theorem direction_mem (i : Fin 14) :
    direction i ∈ dimensionSubgroup F Gamma (Fox.dyadicWeights i) := by
  fin_cases i <;> first
    | exact phi_sq_mem_two
    | exact Y_mem_two _
    | exact Z_mem_three _
    | simp [Fox.dyadicWeights]

theorem all_vectors (H : Subgroup Gamma) (L : V → Gamma)
    (zero : L 0 = 1) (add : ∀ a b, L (a+b) = L a * L b)
    (base : ∀ i, L (basis i) ∈ H) (x : V) : L x ∈ H := by
  have hm (i : Fin 4) : L (Pi.single i (x i)) ∈ H := by
    have h : ∀ a : F, a = 0 ∨ a = 1 := by decide +kernel
    rcases h (x i) with h0 | h1
    · simpa [h0, zero] using H.one_mem
    · rw [h1]
      exact base i
  let y (i : Fin 4) : V := Pi.single i (x i)
  have hex : x = y 0 + y 1 + y 2 + y 3 := by
    ext i
    fin_cases i <;> simp [y]
  rw [hex]
  rw [add, add, add]
  exact H.mul_mem (H.mul_mem (H.mul_mem (hm 0) (hm 1)) (hm 2)) (hm 3)

theorem Z_all (H : Subgroup Gamma) (h : ∀ i, Z (basis i) ∈ H) :
    ∀ x, Z x ∈ H := all_vectors H Z rfl Z_add h
theorem Y_all (H : Subgroup Gamma) (h : ∀ i, Y (basis i) ∈ H) :
    ∀ x, Y x ∈ H := all_vectors H Y rfl Y_add h
theorem X_all (H : Subgroup Gamma) (h : ∀ i, X (basis i) ∈ H) :
    ∀ x, X x ∈ H := all_vectors H X rfl X_add h

theorem gen_top : Subgroup.closure (Set.range gen) = ⊤ := by
  let H := Subgroup.closure (Set.range gen)
  have hφ : phi ∈ H := Subgroup.subset_closure ⟨0,rfl⟩
  have hX : ∀ x, X x ∈ H := X_all H fun i => by
    apply Subgroup.subset_closure
    exact ⟨i.succ, by fin_cases i <;> rfl⟩
  have hY (x : V) : Y x ∈ H := by
    rw [← phi_X]
    exact H.mul_mem (H.mul_mem (H.mul_mem hφ (hX x)) (H.inv_mem hφ)) (H.inv_mem (hX x))
  have hZ (x : V) : Z x ∈ H := by
    rw [← phi_Y]
    exact H.mul_mem (H.mul_mem (H.mul_mem hφ (hY x)) (H.inv_mem hφ)) (H.inv_mem (hY x))
  have hlin (u v : F) : linear u v ∈ H := by
    rw [linear_factor]
    apply H.mul_mem
    · split <;> first | exact H.one_mem | exact hφ
    · split <;> first | exact H.one_mem | exact H.pow_mem hφ 2
  apply top_unique
  intro g _
  rw [decompose g]
  exact H.mul_mem (H.mul_mem (H.mul_mem (hX _) (hY _)) (hZ _)) (hlin _ _)

def spanFrom (n : ℕ) : Subgroup Gamma :=
  Subgroup.closure {x | ∃ i, n ≤ Fox.dyadicWeights i ∧ x = direction i}

theorem span_one : spanFrom 1 = ⊤ := by
  apply top_unique
  rw [← gen_top]
  apply Subgroup.closure_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨i.castLE (by decide), by fin_cases i <;> decide, by fin_cases i <;> rfl⟩

theorem span_Z (n : ℕ) (hn : n ≤ 3) (z : V) : Z z ∈ spanFrom n := by
  apply Z_all
  intro i
  apply Subgroup.subset_closure
  refine ⟨⟨10+i.val, by omega⟩, ?_, ?_⟩
  · fin_cases i <;> exact hn
  · fin_cases i <;> rfl

theorem span_two (g : Gamma) (hu : g.u = 0) (hx : g.x = 0) : g ∈ spanFrom 2 := by
  have hY : ∀ y, Y y ∈ spanFrom 2 := by
    apply Y_all
    intro i
    apply Subgroup.subset_closure
    refine ⟨⟨6+i.val, by omega⟩, ?_, ?_⟩
    · fin_cases i <;> decide
    · fin_cases i <;> rfl
  have hp : phi^2 ∈ spanFrom 2 := Subgroup.subset_closure ⟨5, by decide, rfl⟩
  rw [decompose g, hu, hx, show X 0 = 1 from rfl, one_mul, linear_factor, ite_eq_left rfl, one_mul]
  apply (spanFrom 2).mul_mem ((spanFrom 2).mul_mem (hY _) (span_Z 2 (by decide) _))
  split <;> first | exact hp | exact (spanFrom 2).one_mem

variable {P : Type} [Group P] (f : Gamma →* P)

/-- Only the first three successive tests are needed. -/
structure Detected : Prop where
  first : ∀ g, f g ∈ dimensionSubgroup F P 2 → g.u = 0 ∧ g.x = 0
  second : ∀ g, g.u = 0 → g.x = 0 → f g ∈ dimensionSubgroup F P 3 → g.v = 0 ∧ g.y = 0
  third : ∀ z, f (Z z) ∈ dimensionSubgroup F P 4 → z = 0

def directions (h : Detected f) : Fox.Directions f Fox.dyadicWeights where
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
    have he : g = Z g.z := by ext <;> simp [Z, hu, hx, hv, hy]
    rw [he] at hg ⊢
    by_cases h3 : n ≤ 3
    · exact span_Z n h3 _
    have hz := h.third g.z (dimensionSubgroup_antitone F P (by omega : 4 ≤ n) hg)
    rw [hz, show Z 0 = 1 from rfl]
    exact (spanFrom n).one_mem

end UnitDistance.Octic.Dyadic.Gamma
