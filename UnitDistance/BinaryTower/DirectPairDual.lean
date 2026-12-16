module

public import UnitDistance.BinaryTower.DirectPairDescend
public import UnitDistance.BinaryTower.LeadingKernel

@[expose] public section
/-! Read the independent graded columns by actual binary characters
on a finite quotient, using the character derivatives of SixGrowth. -/
namespace UnitDistance.BinaryTower.Direct.PairTest
open GroupAugmentation SixGrowth

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section

variable {G : Type} [Group G]

def together (a : k) (χ ψ : Character G) : Character G where
  val g := a * χ.val g + ψ.val g
  add g h := by rw [χ.add,ψ.add,mul_add,add_add_add_comm]

def trivialChar (G : Type) [Group G] : Character G := ⟨fun _ => 0,fun _ _ => (zero_add _).symm⟩

theorem trivialChar_D (x : GroupAugmentation.A k G) : (trivialChar G).D x = 0 := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero]
  | add x y hx hy => rw [map_add,hx,hy,zero_add]
  | single g c =>
    rw [show MonoidAlgebra.single g c=c • GroupAugmentation.delta k g by simp [GroupAugmentation.delta],map_smul,
      Character.deltaD]
    simp [trivialChar]

theorem together_D (a : k) (χ ψ : Character G) (x : GroupAugmentation.A k G) :
    (together a χ ψ).D x = a • χ.D x + ψ.D x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add,hx,hy,map_add,map_add,smul_add,add_add_add_comm]
  | single g c =>
    rw [show MonoidAlgebra.single g c=c • GroupAugmentation.delta k g by simp [GroupAugmentation.delta],map_smul,map_smul,map_smul,
      Character.deltaD,Character.deltaD,Character.deltaD]
    change c • (a*χ.val g + ψ.val g) • GroupAugmentation.delta k g = _
    rw [add_smul,smul_add,mul_smul,smul_comm c a]

def reading (v : Fin 6 → GroupAugmentation.A k G) (χ : Character G) : Vec :=
  fun j => augmentation k G (χ.D (v j))

theorem read_all (v : Fin 6 → GroupAugmentation.A k G) (u : Fin 9 → Vec)
    (hu : ∀ i, ∃ χ, reading v χ = u i)
    (h : Submodule.span k (Set.range u) = ⊤) (t : Vec) : ∃ χ, reading v χ = t := by
  have ht : t ∈ Submodule.span k (Set.range u) := by rw [h]; trivial
  induction ht using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    exact hu i
  | zero =>
    refine ⟨trivialChar G,?_⟩
    funext j
    simp [reading,trivialChar_D]
  | add a b _ _ ha hb =>
    obtain ⟨χ,rfl⟩ := ha
    obtain ⟨ψ,rfl⟩ := hb
    refine ⟨together 1 χ ψ,?_⟩
    funext j
    simp [reading,together_D]
  | smul c a _ ha =>
    obtain ⟨χ,rfl⟩ := ha
    refine ⟨together c χ (trivialChar G),?_⟩
    funext j
    simp [reading,together_D,trivialChar_D]

theorem independent (v : ℕ → GroupAugmentation.A k G)
    (hp : ∀ i < 6, augmentation k G (v i) = 0)
    (u : Fin 9 → Vec) (hu : ∀ i, ∃ χ, reading (fun j => v j.val) χ = u i)
    (h : Submodule.span k (Set.range u) = ⊤) :
    Independent v 6 := by
  refine ⟨hp,fun j hj => ?_⟩
  obtain ⟨χ,hχ⟩ := read_all _ u hu h (Pi.single ⟨j,hj⟩ 1)
  refine ⟨χ,?_,fun i hi => ?_⟩
  · simpa [reading] using congrFun hχ ⟨j,hj⟩
  · have hn : (⟨i,hi.trans hj⟩ : Fin 6) ≠ ⟨j,hj⟩ := fun h => hi.ne (congrArg Fin.val h)
    simpa [reading,Pi.single_eq_of_ne hn] using congrFun hχ ⟨i,hi.trans hj⟩

theorem of_squares {F K : Type*} [Field F] [Field K] [CharP K 2] [Algebra (ZMod 2) K]
    {x y : F} (hx : H x = 0) (hy : y^2-y+m.ev x = 0)
    (hp : ((2:ℕ):F)=0) (hd : dyad4.ev x = 0)
    (v : ℕ → GroupAugmentation.A k G) (hv : ∀ i < 6, augmentation k G (v i) = 0)
    {e : F →+* K} {M : Fin 9 → Fin 9 → ZMod 2} (ha : M 5 5 = 1)
    (hs : (fun i j => algebraMap (ZMod 2) K (M i j)) ∈
      squares e (fun i => (tableDigit i).ev x y))
    (hc : ∀ i, ∃ χ, reading (fun j => v j.val) χ = take (M i)) :
    Independent v 6 :=
  independent v hv (fun i => take (M i)) hc (six hx hy hp hd ha hs)

end
end UnitDistance.BinaryTower.Direct.PairTest
