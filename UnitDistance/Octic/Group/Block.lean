module

public import UnitDistance.Octic.Group.Readout
public import UnitDistance.Octic.Group.Magnus

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! # Reading the three translation blocks of a Magnus word -/

noncomputable section
namespace UnitDistance.Octic.Test
open Word GroupAugmentation

def shallow (x : M) := x.first = 0
def deep (x : M) := x.first = 0 ∧ x.second = 0

theorem shallow_mul (x y : M) (hx : shallow x) (hy : shallow y) : shallow (x*y) := by
  simp [shallow, show x.first = 0 from hx, show y.first = 0 from hy]
theorem deep_mul (x y : M) (hx : deep x) (hy : deep y) : deep (x*y) := by
  simp [deep,hx.1,hy.1,Data.mul_second_zero _ _ hy.1,hx.2,hy.2]
theorem third_mul (x y : M) (_ : deep x) (hy : deep y) : (x*y).third = x.third + y.third := by
  ext
  simp [hy.1,hy.2]

theorem bit_shallow (p : M) (v : K) : shallow (bit (p^2) v) := by
  unfold shallow bit
  split <;> simp

theorem read_first {m : ℕ} (a : Fin m → M) (x : Fin m → K)
    (f : Fin m → V →ₗ[K] K)
    (h : ∀ i j, f j (a i).first = if i = j then 1 else 0)
    (j : Fin m) : f j (vec a x).first = x j :=
  (Word.read a (fun _ => True) trivial (by simp) (by simp)
    (fun z => f j z.first) (by simp) (by simp) j (fun i => h i j) x).2

theorem read_second (a : Fin 4 → M) (ha : ∀ i, shallow (a i)) (x : Fin 4 → K)
    (f : Fin 4 → U →ₗ[K] K)
    (h : ∀ i j, f j (a i).second = if i = j then 1 else 0)
    (j : Fin 4) : f j (vec a x).second = x j :=
  (Word.read a shallow rfl shallow_mul ha (fun z => f j z.second) (by simp) (by
    intro u v _ hv
    rw [Data.mul_second_zero _ _ hv,map_add]) j (fun i => h i j) x).2

theorem read_third (a : Fin 4 → M) (ha : ∀ i, deep (a i)) (x : Fin 4 → K)
    (f : Fin 4 → W →ₗ[K] K)
    (h : ∀ i j, f j (a i).third = if i = j then 1 else 0)
    (j : Fin 4) : f j (vec a x).third = x j :=
  (Word.read a deep ⟨rfl,rfl⟩ deep_mul ha (fun z => f j z.third) (by simp) (by
    intro u v hu hv
    rw [third_mul _ _ hu hv,map_add]) j (fun i => h i j) x).2

theorem detects_first (a : Fin 4 → M) (p : M)
    (f : Fin 4 → V →ₗ[K] K) (g : V →ₗ[K] K)
    (fa : ∀ i j, f j (a i).first = if i = j then 1 else 0)
    (fp : ∀ j, f j p.first = 0)
    (gp : g p.first = 1) (x : Fin 4 → K) (u : K)
    (hx : (vec a x).first + (bit p u).first = 0) : u = 0 ∧ x = 0 := by
  have hz : x = 0 := by
    ext j
    have h := congrArg (f j) hx
    have he : f j (bit p u).first = 0 := by unfold bit; split <;> simp [fp]
    rw [map_add,he,add_zero,map_zero,read_first _ _ _ fa] at h
    exact h
  refine ⟨?_,hz⟩
  rw [hz,vec_zero] at hx
  rcases casesF u with h|h
  · exact h
  · simp [h] at hx
    rw [hx,map_zero] at gp
    exact (zero_ne_one gp).elim

theorem detects_second (d : Data) (a : Fin 4 → M) (ha : ∀ i, shallow (a i)) (p : M)
    (f : Fin 4 → U →ₗ[K] K) (g : U →ₗ[K] K)
    (fa : ∀ i j, f j (a i).second = if i = j then 1 else 0)
    (fp : ∀ j, f j (p^2).second = 0)
    (gp : g (p^2).second = 1)
    (fs : ∀ j y, y ∈ d.S → f j y = 0) (gs : ∀ y, y ∈ d.S → g y = 0)
    (x : Fin 4 → K) (v : K) (hx : (vec a x).second + (bit (p^2) v).second ∈ d.S) :
    v = 0 ∧ x = 0 := by
  have hz : x = 0 := by
    ext j
    have h := fs j _ hx
    have he : f j (bit (p^2) v).second = 0 := by unfold bit; split <;> simp [fp]
    rw [map_add,he,add_zero,read_second _ ha _ _ fa] at h
    exact h
  refine ⟨?_,hz⟩
  rw [hz,vec_zero] at hx
  rcases casesF v with h|h
  · exact h
  · simp [h] at hx
    rw [gs _ hx] at gp
    exact (zero_ne_one gp).elim

theorem detects_elementary (d : Data) {m : ℕ} (a : Fin m → M)
    (ha : ∀ i, d.q (a i) ^ 2 = 1) (hc : ∀ i j, Commute (d.q (a i)) (d.q (a j)))
    (f : Fin m → V →ₗ[K] K)
    (hf : ∀ i j, f j (a i).first = if i = j then 1 else 0)
    (x : Elementary.D m)
    (hx : elementary _ ha hc x ∈ dimensionSubgroup K d.Q 2) : x = 1 := by
  change vec (fun i => d.q (a i)) x.toAdd ∈ dimensionSubgroup K d.Q 2 at hx
  rw [vec_map] at hx
  have he := d.first _ hx
  apply Multiplicative.toAdd.injective
  ext j
  rw [← read_first a x.toAdd f hf j, he,map_zero]
  rfl

end UnitDistance.Octic.Test
