module

public import UnitDistance.Octic.Group.Assembly

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Infinitude of the octic cut for arbitrary lifts

All that is required of the completed words is the table of their linear
terms. The final theorem also supplies an explicit example, to separate
this abstract group result from the arithmetic realization problem.
-/

noncomputable section
namespace UnitDistance.Octic.Fox
open GroupAugmentation Sqrt241.Magnus ProCGroups ProCGroups.Presentations Test

abbrev magnus : Source →ₜ* M := CutData.freeDetector (FiniteFreeProTwo.isFree 12)

@[simp] theorem magnus_generator (i : Fin 12) : magnus (sourceGen i) = CutData.generator i :=
  CutData.freeDetector_generator _ _

variable (L : Lifts)

/-- The prescribed elementary images, with no conditions on higher terms. -/
def Realizes : Prop :=
  ∀ j k, (magnus (localWord L j k)).first = Table.inputs.val j k

def model : Pattern M := Pattern.ofFamily (fun j k => magnus (localWord L j k))

theorem model_val (j : Index) (k : Fin (arity j)) :
    (model L).val j k = magnus (localWord L j k) := Pattern.ofFamily_val _ j k

theorem initial_eq (h : Realizes L) : (model L).map (fun g => g.first) = Table.inputs := by
  apply Pattern.ext_val
  intro j k
  rw [Pattern.val_map,model_val]
  exact h j k

abbrev testData := Table.d (model L)

def testProjection :
    Source →ₜ* ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (testData L).Q) where
  toMonoidHom := (testData L).q.comp magnus.toMonoidHom
  continuous_toFun := (continuous_of_discreteTopology :
    Continuous (show M → ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (testData L).Q)
      from (testData L).q)).comp magnus.continuous

theorem testProjection_local (h : Realizes L) (j : Index) (k : Fin (arity j)) :
    testProjection L (localWord L j k) = Table.maps (model L) (initial_eq L h) j (localGen j k) := by
  rw [Table.maps_gen,model_val]
  rfl

theorem kernel_le_test (h : Realizes L) : kernel L ≤ (testProjection L).toMonoidHom.ker := by
  apply closedNormalClosure_le_closed_normal (ProCGroups.ContinuousMonoidHom.isClosed_ker _)
  apply localFamily_image_le_kernel (fun j => Fin (arity j)) LocalGroup localGen
    sourceGen (testData L).Q (testProjection L) (Table.maps (model L) (initial_eq L h)) L
  intro j i
  exact (completedWordEvaluation_completionMap sourceGen _ (testProjection L) _).trans
    (testProjection_local L h j i)

def detector (h : Realizes L) : Cut L →* (testData L).Q :=
  QuotientGroup.lift (kernel L) (testProjection L).toMonoidHom (kernel_le_test L h)

theorem detected (h : Realizes L) : Detected (localMap L) := by
  apply detected_of_comp (localMap L) (detector L h)
  have he : (fun j => (detector L h).comp (localMap L j)) =
      Table.maps (model L) (initial_eq L h) := by
    funext j
    apply local_ext j
    intro i
    rw [MonoidHom.comp_apply,localMap_gen]
    exact testProjection_local L h j i
  rw [he]
  exact Table.detected _ _

/-- The infinite pro-2 group in the octic argument, for *any* completed
local words realizing the specified elementary classes. -/
theorem infinite (h : Realizes L) : Infinite (Cut L) :=
  infinite_of_detected L (detected L h)

def exampleLifts : Lifts := fun j k =>
  wordCompletion _ (Word.vec FreeGroup.of (Table.inputs.val j k))

theorem example_realizes : Realizes exampleLifts := by
  intro j k
  rw [localWord,exampleLifts,completionMap_word]
  let q : FreeGroup (Fin 12) →* M := magnus.toMonoidHom.comp (FreeGroup.lift sourceGen)
  change (q (Word.vec FreeGroup.of (Table.inputs.val j k))).first = _
  rw [← Word.vec_map]
  let p (i : Fin 12) : V →ₗ[K] K := LinearMap.proj i
  have hp : ∀ i j, p j (q (FreeGroup.of i)).first = if i = j then 1 else 0 := by
    intro i j
    change (magnus (FreeGroup.lift sourceGen (FreeGroup.of i))).first j = _
    rw [FreeGroup.lift_apply_of,magnus_generator]
    change e i j = _
    simp [e,Pi.single_apply,eq_comm]
  ext i
  exact read_first _ _ p hp i

theorem infinite_example : Infinite (Cut exampleLifts) := infinite _ example_realizes

end UnitDistance.Octic.Fox
