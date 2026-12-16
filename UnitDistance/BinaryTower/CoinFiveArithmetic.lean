module

public import UnitDistance.BinaryTower.CoinFiveTable
public import UnitDistance.BinaryTower.CoinFiveReadings

@[expose] public section

/-! A first-dyad residue map, possibly composed with a common Frobenius
shift, gives the required rank from the nine actual local readings. -/
namespace UnitDistance.BinaryTower.CoinFive
open GroupAugmentation Module
open TenGrowth (k layer Coeff letter evaluate)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open NumberField
open Direct (B H dyad4 tableDigit)
open DirectRelations (X Y X_map XY_map param digit)
open DirectCode (Fox Chart)
open SixGrowth (Character)
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

variable {F G Q : Type} [Field F] [Algebra k F] [CharP F 2] [Group G] [Group Q]
    {U V : Type} [Ring U] [AddCommGroup V] [Module (A F G) V]
    {W : ℕ → AddSubgroup U} {H' : ℕ → AddSubgroup V} {D : Fox W H' (A F G)}
    {x : ℕ → U} {u : U} {L : ℕ}
    {v : Fin 9 → Q} {χ : Fin 9 → Character Q}

theorem table_column {r s : F} (hr : H r = 0) (hs : s^2-s+Direct.m.ev r = 0)
    (hd : dyad4.ev r = 0) (i : Fin 9) :
    (tableDigit i).ev r s = column (residueBasis r s) i := by
  rw [reduced_digit hr hs hd,packed_eval]
  rfl

theorem residue_column (f : 𝓞 B →+* F) (hd : f (param 0) = 0) (i : Fin 9) :
    f (digit i) = column (residueBasis (f X) (f Y)) i :=
  read_integral f hd i

def rows_of_table
    (p : Chart D (fun n => (power F G n).toAddSubgroup) x u L 8)
    (q : G →* Q) (hv : Subgroup.closure (Set.range v) = ⊤) (hχ : DualUnits χ v)
    {r s : F} (hr : H r = 0) (hs : s^2-s+Direct.m.ev r = 0) (hd : dyad4.ev r = 0)
    (he : ∀ i, reading (pull q (χ i)) (D.ev (x 0)) = (tableDigit i).ev r s) :
    Rows v 8 :=
  rows_of_readings p q hv hχ (residueBasis_independent hr hs hd)
    (fun i => (he i).trans (table_column hr hs hd i))

def rows_of_residue
    (p : Chart D (fun n => (power F G n).toAddSubgroup) x u L 8)
    (q : G →* Q) (hv : Subgroup.closure (Set.range v) = ⊤) (hχ : DualUnits χ v)
    (f : 𝓞 B →+* F) (hd : f (param 0) = 0)
    (he : ∀ i, reading (pull q (χ i)) (D.ev (x 0)) = f (digit i)) : Rows v 8 :=
  rows_of_readings p q hv hχ (residueBasis_independent (X_map f) (XY_map f)
    (reduced_parameter f hd)) (fun i => (he i).trans (residue_column f hd i))

theorem residue_visible
    (p : Chart D (fun n => (power F G n).toAddSubgroup) x u L 8)
    (q : G →* Q) (f : 𝓞 B →+* F) (hd : f (param 0) = 0)
    (he : ∀ i, reading (pull q (χ i)) (D.ev (x 0)) = f (digit i)) :
    induced F G q (D.ev (x 0)) ∈ power F Q 1 ∧
    induced F G q (D.ev (x 0)) ∉ power F Q 2 :=
  visible_at_zero (χ₉ := χ) p q (residueBasis_independent (X_map f) (XY_map f)
    (reduced_parameter f hd)) (fun i => (he i).trans (residue_column f hd i))

omit [Algebra k F] in
def eighth (f : 𝓞 B →+* F) : 𝓞 B →+* F := (iterateFrobenius F 2 3).comp f

omit [Algebra k F] in
theorem eighth_apply (f : 𝓞 B →+* F) (a : 𝓞 B) : eighth f a = f a ^ 8 := rfl

omit [Algebra k F] in
theorem eighth_zero (f : 𝓞 B →+* F) (hd : f (param 0) = 0) :
    eighth f (param 0) = 0 := by
  rw [eighth_apply,hd,zero_pow (by decide : 8 ≠ 0)]

theorem column_eighth (f : 𝓞 B →+* F) (hd : f (param 0) = 0) (i : Fin 9) :
    f (digit i) ^ 8 = column (residueBasis (f X ^ 8) (f Y ^ 8)) i :=
  residue_column (eighth f) (eighth_zero f hd) i

def rows_of_eighth
    (p : Chart D (fun n => (power F G n).toAddSubgroup) x u L 8)
    (q : G →* Q) (hv : Subgroup.closure (Set.range v) = ⊤) (hχ : DualUnits χ v)
    (f : 𝓞 B →+* F) (hd : f (param 0) = 0)
    (he : ∀ i, reading (pull q (χ i)) (D.ev (x 0)) = f (digit i) ^ 8) : Rows v 8 :=
  rows_of_residue p q hv hχ (eighth f) (eighth_zero f hd) he

end
end UnitDistance.BinaryTower.CoinFive
