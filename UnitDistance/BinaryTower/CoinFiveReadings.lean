module

public import UnitDistance.BinaryTower.CoinFiveChart
public import UnitDistance.BinaryTower.DirectDrop

@[expose] public section

/-! Recover a tangent vector from the nine unit readings. The local
dyad group can map into the global group with arbitrary kernel and image. -/
namespace UnitDistance.BinaryTower.CoinFive
open GroupAugmentation Module
open TenGrowth (k layer Coeff letter evaluate)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open DirectGrowth.ExtendField (includeK delta_map extend extend_apply extends_vanish)
open SixGrowth (Character)
open TameGrowth (read read_delta read_zero)
open DirectCode (Chart Fox)

variable {F G Q : Type} [Field F] [Algebra k F] [Group G] [Group Q] {m : ℕ}
  {v : Fin m → Q} {χ : Fin m → Character Q}

def pull (q : G →* Q) (c : Character Q) : Character G where
  val := c.val ∘ q
  add g h := by simp [c.add]

def reading (c : Character Q) : A F Q →ₗ[F] F := extend F (read c)

theorem reading_delta (c : Character Q) (g : Q) :
    reading c (delta F g) = algebraMap k F (c.val g) := by
  rw [reading,← delta_map,extend_apply]
  simp [TameGrowth.read,c.deltaD]

theorem reading_pull (q : G →* Q) (c : Character Q) (x : A F G) :
    reading c (induced F G q x) = reading (pull q c) x := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    change reading c (induced F G q (delta F g)) = reading (pull q c) (delta F g)
    rw [induced_delta,reading_delta,reading_delta]
    rfl
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | smul a x hx => rw [map_smul,map_smul,map_smul,hx]

theorem reading_zero (c : Character Q) {y : A F Q} (hy : y ∈ power F Q 2) :
    reading c y = 0 :=
  LinearMap.mem_ker.mp (extends_vanish
    (l := read c) (n := 2) (fun _ hz => LinearMap.mem_ker.mpr (read_zero c hz)) hy)

def DualUnits (χ : Fin m → Character Q) (v : Fin m → Q) : Prop :=
  ∀ i j, (χ i).val (v j) = if i = j then 1 else 0

theorem reading_tangent (hχ : DualUnits χ v) (a : Fin m → F) (i : Fin m) :
    reading (χ i) (tangent v a) = a i := by
  simp only [tangent,reading,map_sum,map_smul,extend_apply,letter,read_delta,hχ i]
  simp [apply_ite]

theorem first_span (F : Type) [Field F] [Algebra k F]
    (hu : Subgroup.closure (Set.range v) = ⊤) :
    power F Q 1 ≤ Submodule.span F (Set.range (fun i => includeK F Q (letter v i))) ⊔ power F Q 2 := by
  rw [power_succ_eq_generatorImage F Q v hu 0]
  apply iSup_le
  rintro i _ ⟨x,_,rfl⟩
  let a := augmentation F Q x
  have hx : x - a • (1 : A F Q) ∈ power F Q 1 := by
    simp [power_one,a]
  have hm := mul_mem_succ F Q hx (b := (delta F (v i)-1)) (by simp)
  have hi : (delta F (v i)-1) ∈ Submodule.span F
      (Set.range (fun j => includeK F Q (letter v j))) := by
    apply Submodule.subset_span
    exact ⟨i,by simp [letter,delta_map]⟩
  apply Submodule.mem_sup.mpr
  refine ⟨_,Submodule.smul_mem _ a hi,_,hm,?_⟩
  change a • (delta F (v i)-1) + (x - a • 1) * (delta F (v i)-1) = x * (delta F (v i)-1)
  rw [sub_mul,smul_mul_assoc,one_mul,add_comm,sub_add_cancel]

theorem tangent_of_readings (hv : Subgroup.closure (Set.range v) = ⊤)
    (hχ : DualUnits χ v) {y : A F Q} (hy : y ∈ power F Q 1)
    {a : Fin m → F} (he : ∀ i, reading (χ i) y = a i) :
    y - tangent v a ∈ power F Q 2 := by
  have hh := first_span F hv hy
  rw [← Fintype.range_linearCombination] at hh
  obtain ⟨_,⟨b,rfl⟩,z,hz,hb⟩ := Submodule.mem_sup.mp hh
  change tangent v b + z = y at hb
  have ha : a = b := by
    funext i
    rw [← he,← hb,map_add,reading_tangent hχ,reading_zero _ hz,add_zero]
  rwa [ha,← hb,add_sub_cancel_left]

theorem first_column (b : Fin 8 → F) : column b 0 = b 0 := by
  have hu : bits 8 (digit8 0) = Pi.single 0 1 := by
    funext i
    rw [Pi.single_apply]
    revert i
    decide +kernel
  rw [column,hu,Fintype.linearCombination_apply_single,one_smul]

variable {U V : Type} [Ring U] [AddCommGroup V] [Module (A F G) V]
    {W : ℕ → AddSubgroup U} {H : ℕ → AddSubgroup V} {D : Fox W H (A F G)}
    {x : ℕ → U} {u : U} {L : ℕ}
    {v₉ : Fin 9 → Q} {χ₉ : Fin 9 → Character Q} {b : Fin 8 → F}

/-- At local index zero all nine prescribed readings determine the
projected tangent, even when the map on groups is not injective. -/
theorem tangent_at_zero
    (p : Chart D (fun n => (power F G n).toAddSubgroup) x u L 8)
    (q : G →* Q) (hv : Subgroup.closure (Set.range v₉) = ⊤)
    (hχ : DualUnits χ₉ v₉)
    (he : ∀ i, reading (pull q (χ₉ i)) (D.ev (x 0)) = column b i) :
    induced F G q (D.ev (x 0)) - tangent v₉ (column b) ∈ power F Q 2 := by
  apply tangent_of_readings hv hχ (induced_mem_power F G q 1 _ (p.image.letters 0))
  exact fun i => (reading_pull q (χ₉ i) _).trans (he i)

/-- The index-zero letter really has degree one after projection. The
first unit alone detects it, because its digit is 1. -/
theorem visible_at_zero
    (p : Chart D (fun n => (power F G n).toAddSubgroup) x u L 8)
    (q : G →* Q) (hb : LinearIndependent k b)
    (he : ∀ i, reading (pull q (χ₉ i)) (D.ev (x 0)) = column b i) :
    induced F G q (D.ev (x 0)) ∈ power F Q 1 ∧
    induced F G q (D.ev (x 0)) ∉ power F Q 2 := by
  refine ⟨induced_mem_power F G q 1 _ (p.image.letters 0),fun h2 => ?_⟩
  have hh := reading_zero (χ₉ 0) h2
  rw [reading_pull,he,first_column] at hh
  exact hb.ne_zero 0 hh

variable [CharP F 2]

def rows_of_readings
    (p : Chart D (fun n => (power F G n).toAddSubgroup) x u L 8)
    (q : G →* Q) (hv : Subgroup.closure (Set.range v₉) = ⊤)
    (hχ : DualUnits χ₉ v₉) (hb : LinearIndependent k b)
    (he : ∀ i, reading (pull q (χ₉ i)) (D.ev (x 0)) = column b i) : Rows v₉ 8 :=
  rows_of_basis8 p q hv hb (tangent_at_zero p q hv hχ he)

end
end UnitDistance.BinaryTower.CoinFive
