module

public import UnitDistance.Octic.Group.Infinite
public import UnitDistance.Octic.Group.Conjugation
public import UnitDistance.Octic.Short.Quotient
public import UnitDistance.Octic.Short.Maps

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Local embeddings into the short cut

The detector factors through the completed cut for all lifts with the
specified columns. This part needs no exact relation or infinitude assumption.
-/

noncomputable section
namespace UnitDistance.Octic.Short
open GroupAugmentation Sqrt241.Magnus ProCGroups ProCGroups.Presentations Test

abbrev magnus := Fox.magnus

variable (L : Lifts)

/-- The prescribed elementary images, with no conditions on higher terms. -/
def Realizes : Prop :=
  ∀ j k, (magnus (localWord L j k)).first = Binary.val Binary.inputs j k

def model : Pattern M := Binary.ofFamily (fun j k => magnus (localWord L j k))

theorem model_val (j : Index) (k : Fin (arity j)) :
    Binary.val (model L) j k = magnus (localWord L j k) := Binary.val_ofFamily _ j k

theorem initial_eq (h : Realizes L) : (model L).map (fun g => g.first) = Binary.inputs := by
  rw [← Binary.ofFamily_val Binary.inputs]
  rw [← show (fun j k => (magnus (localWord L j k)).first) =
    Binary.val Binary.inputs from funext fun j => funext fun k => h j k]
  apply Pattern.ext_val
  intro j k
  rcases j with i | i | i
  · change Fin 5 at k
    fin_cases k <;> rfl
  · rfl
  · fin_cases i <;> rfl

abbrev testData := Binary.d (model L)

def testProjection :
    Source →ₜ* ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (testData L).Q) where
  toMonoidHom := (testData L).q.comp magnus.toMonoidHom
  continuous_toFun := (continuous_of_discreteTopology :
    Continuous (show M → ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (testData L).Q)
      from (testData L).q)).comp magnus.continuous

theorem testProjection_local (h : Realizes L) (j : Index) (k : Fin (arity j)) :
    testProjection L (localWord L j k) = Binary.maps (model L) (initial_eq L h) j (localGen j k) := by
  rw [Binary.maps_gen,model_val]
  rfl

theorem kernel_le_test (h : Realizes L) : kernel L ≤ (testProjection L).toMonoidHom.ker := by
  apply closedNormalClosure_le_closed_normal (ProCGroups.ContinuousMonoidHom.isClosed_ker _)
  apply localFamily_image_le_kernel (fun j => Fin (arity j)) LocalGroup localGen
    sourceGen (testData L).Q (testProjection L) (Binary.maps (model L) (initial_eq L h)) L
  intro j i
  exact (completedWordEvaluation_completionMap sourceGen _ (testProjection L) _).trans
    (testProjection_local L h j i)

def detector (h : Realizes L) : Cut L →* (testData L).Q :=
  QuotientGroup.lift (kernel L) (testProjection L).toMonoidHom (kernel_le_test L h)

theorem detected (h : Realizes L) : Detected (localMap L) := by
  apply detected_of_comp (localMap L) (detector L h)
  have he : (fun j => (detector L h).comp (localMap L j)) =
      Binary.maps (model L) (initial_eq L h) := by
    funext j
    apply local_ext j
    intro i
    rw [MonoidHom.comp_apply,localMap_gen]
    exact testProjection_local L h j i
  rw [he]
  exact Binary.detected _ _

def exampleLifts : Lifts := fun j k =>
  wordCompletion _ (Word.vec FreeGroup.of (Binary.val Binary.inputs j k))

theorem example_realizes : Realizes exampleLifts := by
  intro j k
  rw [localWord,exampleLifts,completionMap_word]
  let q : FreeGroup (Fin 12) →* M := magnus.toMonoidHom.comp (FreeGroup.lift sourceGen)
  change (q (Word.vec FreeGroup.of (Binary.val Binary.inputs j k))).first = _
  rw [← Word.vec_map]
  let p (i : Fin 12) : V →ₗ[K] K := LinearMap.proj i
  have hp : ∀ i j, p j (q (FreeGroup.of i)).first = if i = j then 1 else 0 := by
    intro i j
    change (magnus (FreeGroup.lift sourceGen (FreeGroup.of i))).first j = _
    rw [FreeGroup.lift_apply_of]
    change (Fox.magnus (Fox.sourceGen i)).first j = _
    rw [Fox.magnus_generator]
    change e i j = _
    simp [e,Pi.single_apply,eq_comm]
  ext i
  exact read_first _ _ p hp i

theorem index {G H : Type} [_root_.Group G] [_root_.Group H] [Finite G]
    (x y : Fin 12 → M) (hx : ∀ i, (x i).first = e i)
    (hy : ∀ i, (y i).first = Table.conjCol i) (ι : H →* G) (hι : Function.Injective ι)
    (π : H →* (testData L).Q) (c : G) (a b : Fin 12 → H)
    (ha : ∀ i, π (a i) = (testData L).q (x i))
    (hb : ∀ i, π (b i) = (testData L).q (y i))
    (hc : ∀ i, c * ι (a i) * c⁻¹ = ι (b i)) :
    2^20 ≤ (Subgroup.centralizer ({c} : Set G)).index :=
  Orbit.index_of_rows (testData L) rfl x y hx hy ι hι π c a b ha hb hc

end UnitDistance.Octic.Short
