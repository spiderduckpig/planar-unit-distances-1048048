module

public import UnitDistance.BinaryTower.CoinFivePole

@[expose] public section

/-! Short binary left inverses certify the two residue digit tables.
Coordinates are needed only on the nine specified field elements. -/
namespace UnitDistance.BinaryTower.CoinFive
open GroupAugmentation Module
open TenGrowth (k layer Coeff letter evaluate)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

variable {f r : ℕ} {F : Type} [Field F] [Algebra k F]

def bits (f n : ℕ) : Vec f := fun i => if n.testBit i.val then 1 else 0

def dot (n : ℕ) : Vec f →ₗ[k] k where
  toFun x := ∑ i, bits f n i * x i
  map_add' _ _ := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum,mul_left_comm]

theorem independent_of_digits {a : Fin 9 → F} (coord : F →ₗ[k] Vec f)
    {digit : Fin 9 → ℕ} (ha : ∀ i, coord (a i) = bits f (digit i))
    {idx : Fin r → Fin 9} (inv : Fin r → ℕ)
    (hi : ∀ i j, dot (inv i) (bits f (digit (idx j))) = if i=j then 1 else 0) :
    Independent a idx := by
  intro s hs he
  obtain ⟨i,hi'⟩ := hs
  have hh := congrArg (fun z => dot (inv i) (coord z)) he
  simp [map_sum,ha,hi,hi'] at hh

variable {Q : Type} [Group Q] {v : Fin 9 → Q} [CharP F 2]

def digit8 : Fin 9 → ℕ := ![1,8,3,9,5,137,57,156,80]

def idx8 : Fin 8 → Fin 9 := ![0,1,2,4,5,6,7,8]

def inv8 : Fin 8 → ℕ := ![167,168,2,116,240,32,112,64]

theorem inverse8 : ∀ i j, dot (inv8 i) (bits 8 (digit8 (idx8 j))) = if i=j then 1 else 0 := by
  decide +kernel

def rows8 (hv : Subgroup.closure (Set.range v) = ⊤)
    {a : Fin 9 → F} (hp : PoleZero v a) (coord : F →ₗ[k] Vec 8)
    (ha : ∀ i, coord (a i) = bits 8 (digit8 i)) : Rows v 8 :=
  rows hv hp (independent_of_digits (idx := idx8) coord ha inv8 inverse8)

def digit10 : Fin 9 → ℕ := ![1,8,13,14,19,268,446,452,608]

def idx10 : Fin 9 → Fin 9 := id

def inv10 : Fin 9 → ℕ := ![967,588,278,18,720,384,704,576,512]

theorem inverse10 : ∀ i j, dot (inv10 i) (bits 10 (digit10 (idx10 j))) = if i=j then 1 else 0 := by
  decide +kernel

def rows10 (hv : Subgroup.closure (Set.range v) = ⊤)
    {a : Fin 9 → F} (hp : PoleZero v a) (coord : F →ₗ[k] Vec 10)
    (ha : ∀ i, coord (a i) = bits 10 (digit10 i)) : Rows v 9 :=
  rows hv hp (independent_of_digits (idx := idx10) coord ha inv10 inverse10)


end
end UnitDistance.BinaryTower.CoinFive
