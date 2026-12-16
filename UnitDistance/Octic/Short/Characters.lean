module

public import UnitDistance.Octic.Short.Rows
public import UnitDistance.Octic.Short.Detected
public import UnitDistance.GroupAugmentationFoxCharacters

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! # Reading the actual Fox matrix with elementary characters -/

noncomputable section
namespace UnitDistance.Octic.Short
open GroupAugmentation

variable {P : Type} [Group P]

namespace Probe

def ofChar (χ : P →* Multiplicative K) : Probe P 1 where
  φ := Difference.eval K (fun g => (χ g).toAdd)
  kill := by
    intro x hx
    apply Difference.eval_zero K (MonoidHom.id P) Function.surjective_id 1
      (fun g => (χ g).toAdd) _ x hx
    intro y z
    simp

@[simp] theorem ofChar_letter (χ : P →* Multiplicative K) (x : P) :
    (ofChar χ).φ (letter x) = (χ x).toAdd := by
  have h : (ofChar χ).φ (delta K (1:P)) = (χ 1).toAdd := Difference.eval_delta _ _ _
  rw [delta_one,map_one χ] at h
  rw [letter,map_sub,h]
  change Difference.eval K (fun g => (χ g).toAdd) (delta K x) - 0 = _
  rw [Difference.eval_delta,sub_zero]

def plus {d : ℕ} (p q : Probe P d) : Probe P d where
  φ := p.φ + q.φ
  kill := by
    intro x hx
    have hp : p.φ x = 0 := p.kill hx
    have hq : q.φ x = 0 := q.kill hx
    change p.φ x + q.φ x = 0
    rw [hp,hq,add_zero]

end Probe

namespace Blocks

variable (g : Letters → P) (w : Words)

/-- The local generator coordinates and dual basis of the global generators. -/
structure Labels where
  χ : Letters → P →* Multiplicative K
  gen_val : ∀ i j, (χ i (g j)).toAdd = if i = j then 1 else 0
  word_val : ∀ j k i, (χ i (gen g w j k)).toAdd = Binary.val Binary.inputs j k i

namespace Labels
variable {g w} (q : Labels g w)
include q

theorem aug (j : Index) (k : Fin (arity j)) (i : Letters) :
    augmentation K P (foxDerivative K P g (w j k) i) = Binary.val Binary.inputs j k i := by
  have h := foxDerivative_character P g (q.χ i) (w j k)
  rw [← q.word_val]
  simpa only [q.gen_val,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,
    ite_true,gen,K] using h

theorem lin (i : Letters) : dA g w i + dB g w i + dC g w i ∈ Fil P 1 := by
  rw [Fil,power_one,LinearMap.mem_ker]
  change augmentation K P _ = 0
  unfold dA dB dC
  rw [map_add,map_add,q.aug,q.aug,q.aug]
  revert i
  decide +kernel

theorem frob (i : Letters) : dF g w i + dR g w i ∈ Fil P 1 := by
  rw [Fil,power_one,LinearMap.mem_ker]
  change augmentation K P _ = 0
  unfold dF dR
  rw [map_add,q.aug,q.aug]
  revert i
  decide +kernel

def probe (i : Letters) := Probe.ofChar (q.χ i)

theorem read (j : Index) (k : Fin (arity j)) (i : Letters) :
    (q.probe i).φ (letter (gen g w j k)) = Binary.val Binary.inputs j k i := by
  rw [probe,Probe.ofChar_letter,q.word_val]

end Labels
end Blocks

def charM (i : Fin 12) : Test.M →* Multiplicative K where
  toFun x := Multiplicative.ofAdd (x.first i)
  map_one' := rfl
  map_mul' _ _ := rfl

def charQ (d : Test.Data) (i : Fin 12) : d.Q →* Multiplicative K :=
  QuotientGroup.lift d.N (charM i) (by
    intro x hx
    have hz := ((d.q_eq_one x).mp (QuotientGroup.eq_one_iff x |>.mpr hx)).1
    change Multiplicative.ofAdd (x.first i) = 1
    rw [hz]
    rfl)

def labels (L : Lifts) [Finite (Cut L)] (h : Realizes L) (w : Blocks.Words)
    (hw : ∀ j k, FreeGroup.lift (generators L) (w j k) = localMap L j (localGen j k)) :
    Blocks.Labels (generators L) w where
  χ i := (charQ _ i).comp (detector L h)
  gen_val i j := by
    change (Fox.magnus (Fox.sourceGen j)).first i = _
    rw [Fox.magnus_generator]
    change Sqrt241.Magnus.e j i = _
    simp [Sqrt241.Magnus.e,Pi.single_apply]
  word_val j k i := by
    rw [Blocks.gen,hw,localMap_gen]
    change (magnus (localWord L j k)).first i = _
    rw [h j k]

end UnitDistance.Octic.Short
