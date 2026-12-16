module

public import UnitDistance.BinaryTower.JetThree
public import UnitDistance.BinaryTower.JetThreeProduct
public import UnitDistance.BinaryTower.StripJetDescent

/-! Reading only inertia letters drops the clock terms. The ordered
coefficient of an orbit product is detected by three residue tests. -/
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
open Reading (orbit_first read_X read_one)
variable {d H : ℕ}
local notation "I" => Fin (d+2)

theorem clock_zero (i n : ℕ) :
    coefficient [idx d i] ((clock (X : I → Free I))^n) = 0 := by
  have he : idx d i ≠ Fin.last (d+1) := by
    intro h
    exact (Nat.mod_lt i (Nat.succ_pos d)).ne (congrArg Fin.val h)
  have hl : coefficient [idx d i] (clock (X : I → Free I)) = 0 := by
    rw [clock,map_add,read_one,read_X]
    simp [he]
  induction n with
  | zero => simp [read_one]
  | succ n ih => rw [pow_succ,(Reading.product _ _).2.1,ih,hl,mul_zero,zero_mul,zero_add]

theorem orbit_zero (s : ℕ) :
    coefficient [] (orbit H (X : I → Free I) s) = 0 :=
  LinearMap.mem_ker.mp (coefficient_zero (n:=1) (by simp) ((orb_weight X H).letters s))

theorem orbit_two (a b s : ℕ) :
    coefficient [idx d a,idx d b] (orbit H (X : I → Free I) s) = 0 := by
  rw [orbit,← pow_mul, (Reading.product _ _).2.2, (Reading.product _ _).2.2,
    (Reading.product _ _).1, clock_zero, clock_zero, read_X, read_X]
  simp [read_X]

def read3 (d a b c : ℕ) : Free (Fin (d+2)) →ₗ[k] k := coefficient [idx d a,idx d b,idx d c]

theorem read_short (a b c s t : ℕ) :
    read3 d a b c (orbit H X s * orbit H X t) = 0 := by
  rw [read3, product, orbit_zero, orbit_zero, orbit_two, orbit_two]
  simp

theorem read_triple (a b c i j l : ℕ) :
    read3 d a b c (orbit H X i * orbit H X j * orbit H X l) =
      (if a%(d+1) = i%(d+1) then 1 else 0) * (if b%(d+1) = j%(d+1) then 1 else 0) *
      (if c%(d+1) = l%(d+1) then 1 else 0) := by
  rw [read3, product,(Reading.product _ _).1,(Reading.product _ _).2.1,
    (Reading.product _ _).2.2]
  simp [orbit_zero,orbit_first,idx,Fin.ext_iff]

theorem read_miss {a b c i j l : ℕ}
    (h : (a%(d+1),b%(d+1),c%(d+1)) ≠ (i%(d+1),j%(d+1),l%(d+1))) :
    read3 d a b c (orbit H X i * orbit H X j * orbit H X l) = 0 := by
  rw [read_triple]
  split_ifs with ha hb hc
  · exact (h (by rw [ha,hb,hc])).elim
  all_goals simp

theorem read_repeated {a b c : ℕ} (h : TripleOK (d+1) a b c)
    (i j l : ℕ) (he : i = l ∨ j = l) :
    read3 d a b c (orbit H X i * orbit H X j * orbit H X l) = 0 := by
  apply read_miss
  intro ht
  simp only [Prod.mk.injEq] at ht
  rcases he with rfl|rfl
  · exact h.2.1 (ht.1.trans ht.2.2.symm)
  · exact h.2.2.1 (ht.2.1.trans ht.2.2.symm)

theorem read_forbidden {a b c : ℕ} (h : TripleOK (d+1) a b c) (s : ℕ) :
    let x := shiftLetters (orbit H (X : I → Free I)) s
    read3 d a b c (x 3*x 4*x 5 + (x 3*x 5*x 4 + (x 4*x 5*x 3 + x 5*x 4*x 3))) = 0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.2.2.2 ⟨(3+s)%(d+1),Nat.mod_lt _ (Nat.succ_pos d)⟩
  have h₄' : ((3+s)%(d+1)+1)%(d+1) = (4+s)%(d+1) := by
    rw [Nat.mod_add_mod,show 3+s+1 = 4+s by omega]
  have h₅' : ((3+s)%(d+1)+2)%(d+1) = (5+s)%(d+1) := by
    rw [Nat.mod_add_mod,show 3+s+2 = 5+s by omega]
  simp only [h₄',h₅'] at h₁ h₂ h₃ h₄
  dsimp only [shiftLetters]
  rw [map_add,map_add,map_add,read_miss h₁,read_miss h₂,read_miss h₃,read_miss h₄]
  simp

end Cubic
end

end UnitDistance.BinaryTower.Presentation.Cycling
