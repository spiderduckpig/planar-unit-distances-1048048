module

public import UnitDistance.Octic.Short.Blocks

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! # Lifting the projected generators of the graded kernel -/

noncomputable section
namespace UnitDistance.Octic.Short

open GroupAugmentation
variable {P : Type} [Group P]

theorem Graded.two_letters {d e : ℕ} {g h : P} (hg : letter g ∈ Fil P d)
    (hh : letter h ∈ Fil P e) (T : ℕ → Submodule K (R P))
    (hlo : ∀ n, Fil P (n+1) ≤ T n)
    (hgen : ∀ n x, x ∈ Fil P n → x * letter g * letter h ∈ T (n+d+e))
    (n : ℕ) : (((Graded.full P).times hg).times hh).sub n ≤ T n := by
  by_cases hne : n < e
  · rw [Graded.times_low _ _ _ hne]
    exact hlo _
  obtain ⟨m,rfl⟩ : ∃ m, n = m+e := ⟨n-e, by omega⟩
  rw [Graded.times_sub]
  refine sup_le ?_ (hlo _)
  rintro _ ⟨z,hz,rfl⟩
  have hbot (v : R P) (hv : v ∈ Fil P (m+1)) : v * letter h ∈ T (m+e) := by
    apply hlo
    rw [show m+e+1 = m+1+e by omega]
    exact mul_mem_add K P hv hh
  by_cases hmd : m < d
  · rw [Graded.times_low _ _ _ hmd] at hz
    exact hbot z hz
  obtain ⟨k,rfl⟩ : ∃ k, m = k+d := ⟨m-d, by omega⟩
  rw [Graded.times_sub] at hz
  obtain ⟨_,⟨u,hu,rfl⟩,v,hv,rfl⟩ := Submodule.mem_sup.mp hz
  rw [rightMul_apply,rightMul_apply,add_mul]
  exact Submodule.add_mem _ (hgen k u hu) (hbot v hv)

namespace Blocks

def coord (P : Type) [Group P] (j : Index) (i : Fin (arity j)) : Rows P →ₗ[K] R P where
  toFun x := x j i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coord_apply (j : Index) (i : Fin (arity j)) (x : Rows P) :
    coord P j i x = x j i := rfl

variable [Finite P] (g : Letters → P) (w : Words)

abbrev extras (n : ℕ) := Savings.extra (source g w) (target g) (J P) (total g w) (n+1)

theorem source_smul {n m : ℕ} {y : Rows P} (hy : y ∈ source g w (n+1))
    {x : R P} (hx : x ∈ Fil P m) : x • y ∈ source g w (m+n+1) := by
  rw [mem_succ] at hy ⊢
  intro j
  refine ⟨fun i => mul_mem_add K P hx ((hy j).1 i), ?_⟩
  change (∑ i, (x*y j i) * letter (gen g w j i)) = 0
  simp only [mul_assoc,← Finset.mul_sum]
  change x * foxMap K P (gen g w j) (y j) = 0
  rw [(hy j).2,mul_zero]

theorem source_extra (n : ℕ) : source g w (n+2) ≤ extras g w n := by
  intro x hx
  exact ⟨⟨decreasing g w (Nat.le_succ _) hx, filtered g w _ ⟨_,hx,rfl⟩⟩,test_le g w _ hx⟩

theorem extra_smul {n m : ℕ} {y : Rows P} (hy : y ∈ extras g w n)
    {x : R P} (hx : x ∈ Fil P m) : x • y ∈ extras g w (m+n) := by
  have h := source_smul g w hy.1.1 hx
  refine ⟨⟨h, ?_⟩, ?_⟩
  · change total g w (x • y) ∈ target g (m+n+2)
    have hh : total g w y ∈ target g (n+2) := hy.1.2
    refine ⟨?_, (filtered g w _ ⟨_,h,rfl⟩).2⟩
    rw [total_smul]
    apply (mem_coefficientPower K P (m+n+1) _).mpr
    intro i
    have hhi := (mem_coefficientPower K P (n+1) _).mp hh.1 i
    change x * total g w y i ∈ Fil P (m+n+1)
    rw [Nat.add_assoc]
    exact mul_mem_add K P hx hhi
  · intro j
    apply (mem_coefficientPower K P (m+n+1) _).mpr
    intro i
    have ht := (mem_coefficientPower K P (n+1) _).mp (hy.2 j) i
    change x * y (tame j) i ∈ Fil P (m+n+1)
    rw [Nat.add_assoc]
    exact mul_mem_add K P hx ht

theorem from_rows (s : Three P) (u v z : Rows P)
    (hu : u ∈ extras g w 2) (hv : v ∈ extras g w 3) (hz : z ∈ extras g w 3)
    (hu7 : u seven (0 : Fin 1) = letter s.a * letter s.c)
    (hz7 : z seven (0 : Fin 1) = letter (s.f^2) * letter s.c)
    (hv7 : v seven (0 : Fin 1) = 0)
    (hvf : v (dy 0) (0 : Fin 5) = letter (s.f^2) * letter s.f) :
    Nonempty (Leading g w) := by
  let π := coord P seven (0 : Fin 1)
  let ρ := coord P (dy 0) (0 : Fin 5)
  refine ⟨⟨s,π,ρ,source_extra g w,?_,?_,?_⟩⟩
  · intro n x hx
    rw [mem_succ g w (n+1)] at hx
    exact ⟨(hx seven).1 (0 : Fin 1), (hx (dy 0)).1 (0 : Fin 5)⟩
  · let T := fun n => (extras g w n).map π ⊔ Fil P (n+1)
    intro n
    apply sup_le
    · apply Graded.two_letters (letter_one s.a) (letter_one s.c) T (fun _ => le_sup_right) _ n
      intro m x hx
      apply Submodule.mem_sup_left
      refine ⟨x • u,extra_smul g w hu hx,?_⟩
      change x * u seven (0 : Fin 1) = _
      rw [hu7,mul_assoc]
    · apply Graded.two_letters (letter_two s.f) (letter_one s.c) T (fun _ => le_sup_right) _ n
      intro m x hx
      apply Submodule.mem_sup_left
      refine ⟨x • z,extra_smul g w hz hx,?_⟩
      change x * z seven (0 : Fin 1) = _
      rw [hz7,mul_assoc]
  · let T := fun n => (extras g w n ⊓ (Fil P (n+1)).comap π).map ρ ⊔ Fil P (n+1)
    intro n
    apply Graded.two_letters (letter_two s.f) (letter_one s.f) T (fun _ => le_sup_right) _ n
    intro m x hx
    apply Submodule.mem_sup_left
    refine ⟨x • v,⟨extra_smul g w hv hx,?_⟩,?_⟩
    · change x * v seven (0 : Fin 1) ∈ Fil P (m+4)
      rw [hv7,mul_zero]
      exact Submodule.zero_mem _
    · change x * v (dy 0) (0 : Fin 5) = _
      rw [hvf,mul_assoc]

end Blocks
end UnitDistance.Octic.Short
