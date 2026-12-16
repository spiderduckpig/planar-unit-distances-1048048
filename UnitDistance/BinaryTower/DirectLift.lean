module

public import UnitDistance.BinaryTower.DirectBasis

@[expose] public section

/-! Four explicit relative units lift the four positive generators. -/
namespace UnitDistance.BinaryTower.Direct
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open NumberField Polynomial
noncomputable section

def shift (i : Fin 4) : V :=
  ![minus,⟨0,-1,-1,-1,0,0,0,0,0⟩,⟨0,0,-1,0,0,0,0,0,0⟩,⟨0,0,0,-1,-1,0,1,0,0⟩] i

theorem shift_relation (i : Fin 4) :
    (((shift i).mul (shift i)).add (shift i)).add m = smallUnit i.succ := by
  fin_cases i <;> decide +kernel

def liftValue (i : Fin 4) : 𝓞 B :=
  integralEta + algebraMap (𝓞 A) (𝓞 B) ((shift i).ev root)

theorem lift_norm (i : Fin 4) : RingOfIntegers.norm A (liftValue i) = (unitA i.succ).val := by
  apply IsFractionRing.injective (𝓞 A) A
  change Algebra.norm A (algebraMap (𝓞 B) B (liftValue i)) = _
  rw [liftValue,map_add,← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply (𝓞 A) A B,val_unitA,← shift_relation,
    V.ev_add,V.ev_add,V.ev_mul eq_root,
    map_add (algebraMap (𝓞 A) A),map_add (algebraMap (𝓞 A) A),map_mul,
    V.map_ev _ (algebraMap (𝓞 A) A),V.map_ev m (algebraMap (𝓞 A) A)]
  exact (norm_shift ((shift i).ev theta)).trans (by rw [sq]; rfl)

theorem lift_isUnit (i : Fin 4) : IsUnit (liftValue i) := by
  rw [← RingOfIntegers.isUnit_norm_of_isGalois (K:=A),lift_norm]
  exact (unitA i.succ).isUnit

def unitB (i : Fin 4) : (𝓞 B)ˣ := (lift_isUnit i).unit

def down : (𝓞 B)ˣ →* (𝓞 A)ˣ := Units.map (RingOfIntegers.norm A)
def up : (𝓞 A)ˣ →* (𝓞 B)ˣ := Units.map (algebraMap (𝓞 A) (𝓞 B))

theorem down_unit (i : Fin 4) : down (unitB i) = unitA i.succ := Units.ext (lift_norm i)

theorem down_up (x : (𝓞 A)ˣ) : down (up x) = x^2 := by
  apply Units.ext
  change RingOfIntegers.norm A (algebraMap (𝓞 A) (𝓞 B) x.val) = _
  rw [RingOfIntegers.norm_algebraMap,degree_relB,Units.val_pow_eq_pow_val]

theorem unit_zero : unitA 0 = -1 := by
  apply Units.ext
  rw [val_unitA]
  simp [smallUnit,minus,V.ev_C]

theorem down_nonzero (i : Fin 5) (h : i ≠ 0) : ∃ v, down v = unitA i := by
  obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero h
  exact ⟨unitB i,down_unit i⟩

theorem down_product (s : Finset (Fin 5)) (h : 0 ∉ s) :
    ∃ v, down v = ∏ i ∈ s, unitA i := by
  have hc : (∏ i ∈ s, unitA i) ∈ down.range := by
    refine Subgroup.prod_mem _ fun i hi => ?_
    exact down_nonzero i (by rintro rfl; exact h hi)
  exact hc

end

end UnitDistance.BinaryTower.Direct
