module

public import UnitDistance.BinaryTower.CoinFiveBasis

@[expose] public section

/-! Reduction of the actual nine integral digits at the first dyad,
including any common Frobenius shift in the residue homomorphism. -/
namespace UnitDistance.BinaryTower.CoinFive
open Direct (V W H m dyad4 tableDigit B)
open DirectRelations (X Y digit param)
open NumberField
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
noncomputable section

def bitZ (n j : ℕ) : ℤ := if n.testBit j then 1 else 0

def packed (n : ℕ) : W :=
  ⟨⟨bitZ n 0,bitZ n 1,bitZ n 2,bitZ n 3,0,0,0,0,0⟩,
   ⟨bitZ n 4,bitZ n 5,bitZ n 6,bitZ n 7,0,0,0,0,0⟩⟩

def correction : Fin 9 → W :=
  ![⟨⟨0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,0,0,1,1,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨0,1,0,0,1,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨0,1,1,1,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨0,1,1,1,1,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨0,0,0,1,0,0,0,0,0⟩,⟨1,0,0,1,1,0,0,0,0⟩⟩,
    ⟨⟨1,0,1,1,0,0,0,0,0⟩,⟨0,1,0,0,1,0,0,0,0⟩⟩,
    ⟨⟨0,0,0,0,0,0,0,0,0⟩,⟨0,1,1,1,0,0,0,0,0⟩⟩]

theorem reduced : ∀ i : Fin 9, (tableDigit i).rem 2 =
    ((packed (![1,8,3,9,5,137,57,156,80] i)).add
      ((W.C dyad4).mul (correction i))).rem 2 := by
  decide +kernel

variable {F : Type} [Field F] [Algebra (ZMod 2) F] [CharP F 2] {x y : F}

omit [CharP F 2] in
theorem packed_eval (x y : F) (n : ℕ) :
    (packed n).ev x y = ∑ i : Fin 8,
      (if n.testBit i.val then (1 : ZMod 2) else 0) • residueBasis x y i := by
  have hh (j : ℕ) : algebraMap (ZMod 2) F (if n.testBit j then 1 else 0) = (bitZ n j : F) := by
    unfold bitZ
    split <;> simp
  simp [Fin.sum_univ_succ,residueBasis,Algebra.smul_def,hh,packed,W.ev,V.ev]
  ring

omit [Algebra (ZMod 2) F] in
theorem reduced_digit (hx : H x = 0) (hy : y^2-y+m.ev x = 0)
    (hd : dyad4.ev x = 0) (i : Fin 9) :
    (tableDigit i).ev x y = (packed (![1,8,3,9,5,137,57,156,80] i)).ev x y := by
  have hp : ((2:ℕ):F) = 0 := CharP.cast_eq_zero F 2
  have h := congrArg (fun a => W.ev a x y) (reduced i)
  simpa only [W.ev_rem hp,W.ev_add,W.ev_mul hx hy,W.ev_C,hd,zero_mul,add_zero] using h

omit [Algebra (ZMod 2) F] [CharP F 2] in
theorem reduced_parameter (f : 𝓞 B →+* F) (hd : f (param 0) = 0) :
    dyad4.ev (f X) = 0 :=
  (DirectRelations.param_ev f 0).trans hd

theorem read_integral (f : 𝓞 B →+* F) (hd : f (param 0) = 0) (i : Fin 9) :
    f (digit i) = ∑ j : Fin 8,
      (if (![1,8,3,9,5,137,57,156,80] i : ℕ).testBit j.val then (1 : ZMod 2) else 0) •
        residueBasis (f X) (f Y) j := by
  rw [DirectRelations.digit_residue f CharTwo.two_eq_zero,
    reduced_digit (DirectRelations.X_map f) (DirectRelations.XY_map f)
      (reduced_parameter f hd),packed_eval]

end
end UnitDistance.BinaryTower.CoinFive
