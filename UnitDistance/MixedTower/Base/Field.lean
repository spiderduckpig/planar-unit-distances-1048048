module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-!
# The dihedral base field

The relations exhibit the four roots ±u, ±v of the same quartic. The
degree calculation will also use the local ramification at 3.
-/

noncomputable section
open NumberField Polynomial
namespace UnitDistance.MixedTower.Base

structure Data (B : Type) [Field B] [NumberField B] where
  i : B
  r : B
  u : B
  v : B
  i_sq : i ^ 2 = -1
  r_sq : r ^ 2 = 15
  u_sq : u ^ 2 = 45 + 12 * r
  uv : u * v = 3 * i * r
  gen : IntermediateField.adjoin ℚ ({i,u} : Set B) = ⊤

def quartic : ℚ[X] := X ^ 4 - 90 * X ^ 2 - 135

theorem quartic_ne : quartic ≠ 0 := by
  intro h
  have := congrArg (eval (0 : ℚ)) h
  norm_num [quartic, map_ofNat] at this

theorem quartic_root {E : Type} [Field E] [CharZero E] {r u : E}
    (hr : r ^ 2 = 15) (hu : u ^ 2 = 45 + 12 * r) :
    u ∈ quartic.rootSet E := by
  refine mem_rootSet.mpr ⟨quartic_ne, ?_⟩
  norm_num [quartic, map_ofNat]
  linear_combination (u^2 - 45 + 12*r) * hu + 144 * hr

namespace Data
variable {B : Type} [Field B] [NumberField B] (D : Data B)

theorem i_ne : D.i ≠ 0 := by
  intro h
  have := D.i_sq
  norm_num [h] at this

theorem r_ne : D.r ≠ 0 := by
  intro h
  have := D.r_sq
  norm_num [h] at this

theorem uv_ne : D.u * D.v ≠ 0 := by
  rw [D.uv]
  exact mul_ne_zero (mul_ne_zero (by norm_num) D.i_ne) D.r_ne

theorem u_ne : D.u ≠ 0 := left_ne_zero_of_mul D.uv_ne
theorem v_ne : D.v ≠ 0 := right_ne_zero_of_mul D.uv_ne

theorem v_sq : D.v ^ 2 = 45 - 12 * D.r := by
  apply mul_left_cancel₀ (pow_ne_zero 2 D.u_ne)
  rw [← mul_pow, D.uv, D.u_sq, mul_pow, mul_pow, D.i_sq, D.r_sq]
  linear_combination 144 * D.r_sq

theorem factor :
    quartic.map (algebraMap ℚ B) =
      (X - C D.u) * (X - C (-D.u)) * ((X - C D.v) * (X - C (-D.v))) := by
  have hu := congrArg (C : B →+* B[X]) D.u_sq
  have hv := congrArg (C : B →+* B[X]) D.v_sq
  have hr := congrArg (C : B →+* B[X]) D.r_sq
  norm_num [quartic, map_ofNat] at *
  linear_combination (X^2 - C D.v ^ 2) * hu + (X^2 - 45 - 12 * C D.r) * hv + 144 * hr

include D

theorem splitting : IsSplittingField ℚ B quartic := by
  apply isSplittingField_iff_intermediateField.mpr
  constructor
  · rw [D.factor]
    exact ((Splits.X_sub_C _).mul (.X_sub_C _)).mul ((Splits.X_sub_C _).mul (.X_sub_C _))
  let L := IntermediateField.adjoin ℚ (quartic.rootSet B)
  have hu : D.u ∈ L := IntermediateField.subset_adjoin _ _ (quartic_root D.r_sq D.u_sq)
  have hv : D.v ∈ L := IntermediateField.subset_adjoin _ _
    (quartic_root (r := -D.r) (by rw [neg_sq,D.r_sq]) (by rw [D.v_sq]; ring))
  have hr : D.r ∈ L := by
    rw [show D.r = (D.u^2 - 45)/12 by rw [D.u_sq]; ring]
    exact L.div_mem (L.sub_mem (pow_mem hu 2) (ofNat_mem L _)) (ofNat_mem L _)
  have hi : D.i ∈ L := by
    rw [show D.i = D.u * D.v / (3 * D.r) by
      rw [D.uv,eq_div_iff (mul_ne_zero (by norm_num) D.r_ne)]; ring]
    exact L.div_mem (L.mul_mem hu hv) (L.mul_mem (ofNat_mem L _) hr)
  apply top_unique
  rw [← D.gen,IntermediateField.adjoin_le_iff]
  exact Set.insert_subset hi (Set.singleton_subset_iff.mpr hu)

theorem galois : IsGalois ℚ B := by
  have := D.splitting
  have := Normal.of_isSplittingField (F := ℚ) (E := B) quartic
  exact ⟨⟩

theorem ext_aut {σ τ : Gal(B/ℚ)} (hi : σ D.i = τ D.i) (hu : σ D.u = τ D.u) : σ = τ := by
  ext x
  have hx : x ∈ IntermediateField.adjoin ℚ ({D.i,D.u} : Set B) := D.gen.symm ▸
    IntermediateField.mem_top
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => simp at hx; rcases hx with rfl|rfl <;> assumption
  | algebraMap x => simp
  | add x y _ _ a b => rw [map_add,map_add,a,b]
  | mul x y _ _ a b => rw [map_mul,map_mul,a,b]
  | inv x _ a => rw [map_inv₀,map_inv₀,a]

theorem i_int : IsIntegral ℤ D.i := by
  apply IsIntegral.of_pow (n := 2) (by decide)
  rw [D.i_sq]
  exact isIntegral_one.neg

theorem r_int : IsIntegral ℤ D.r := by
  apply IsIntegral.of_pow (n := 2) (by decide)
  rw [D.r_sq]
  exact_mod_cast (isIntegral_natCast (R := ℤ) (B := B) 15)

theorem u_int : IsIntegral ℤ D.u := by
  apply IsIntegral.of_pow (n := 2) (by decide)
  rw [D.u_sq]
  exact_mod_cast (isIntegral_natCast (R := ℤ) (B := B) 45).add
    ((isIntegral_natCast 12).mul D.r_int)

theorem v_int : IsIntegral ℤ D.v := by
  apply IsIntegral.of_pow (n := 2) (by decide)
  rw [D.v_sq]
  exact_mod_cast (isIntegral_natCast (R := ℤ) (B := B) 45).sub
    ((isIntegral_natCast 12).mul D.r_int)

def iO : 𝓞 B := ⟨D.i,D.i_int⟩
def rO : 𝓞 B := ⟨D.r,D.r_int⟩
def uO : 𝓞 B := ⟨D.u,D.u_int⟩
def vO : 𝓞 B := ⟨D.v,D.v_int⟩

@[simp] theorem coe_iO : (D.iO : B) = D.i := rfl
@[simp] theorem coe_rO : (D.rO : B) = D.r := rfl
@[simp] theorem coe_uO : (D.uO : B) = D.u := rfl
@[simp] theorem coe_vO : (D.vO : B) = D.v := rfl

theorem iO_sq : D.iO ^ 2 = -1 := by
  apply RingOfIntegers.ext
  push_cast
  simpa [map_ofNat] using D.i_sq

theorem rO_sq : D.rO ^ 2 = 15 := by
  apply RingOfIntegers.ext
  push_cast
  simpa [map_ofNat] using D.r_sq

theorem uO_sq : D.uO ^ 2 = 45 + 12 * D.rO := by
  apply RingOfIntegers.ext
  push_cast
  simpa [map_ofNat] using D.u_sq

theorem vO_sq : D.vO ^ 2 = 45 - 12 * D.rO := by
  apply RingOfIntegers.ext
  push_cast
  simpa [map_ofNat] using D.v_sq

theorem uvO : D.uO * D.vO = 3 * D.iO * D.rO := by
  apply RingOfIntegers.ext
  push_cast
  simpa [map_ofNat] using D.uv

end Data

def realR := Real.sqrt 15
def realU := Real.sqrt (45 + 12 * realR)

theorem realR_pos : 0 < realR := Real.sqrt_pos.mpr (by norm_num)
theorem realU_pos : 0 < realU := Real.sqrt_pos.mpr (by have := realR_pos; positivity)

/-- Existence with the specified complex embedding and the positive choices
of the two real generators. -/
theorem exists_data :
    ∃ (B : Type) (_ : Field B) (_ : NumberField B) (D : Data B) (s : B →ₐ[ℚ] ℂ),
      s D.i = Complex.I ∧ s D.r = realR ∧ s D.u = realU := by
  let r : ℂ := realR
  let u : ℂ := realU
  have hr : r^2 = 15 := by
    unfold r
    exact_mod_cast (show realR ^ 2 = 15 from Real.sq_sqrt (by norm_num))
  have hu : u^2 = 45 + 12 * r := by
    unfold u r
    exact_mod_cast (show realU ^ 2 = 45 + 12 * realR from Real.sq_sqrt
      (by have := realR_pos; positivity))
  have hu0 : u ≠ 0 := Complex.ofReal_ne_zero.mpr realU_pos.ne'
  let L := IntermediateField.adjoin ℚ ({Complex.I,u} : Set ℂ)
  have hiL : Complex.I ∈ L :=
    IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
  have huL : u ∈ L :=
    IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hrL : r ∈ L := by
    rw [show r = (u^2 - 45)/12 by rw [hu]; ring]
    exact L.div_mem (L.sub_mem (pow_mem huL 2) (ofNat_mem L _)) (ofNat_mem L _)
  have : FiniteDimensional ℚ L := by
    apply IntermediateField.finiteDimensional_adjoin
    intro x hx
    simp at hx
    rcases hx with rfl | rfl
    · apply IsIntegral.of_pow (n := 2) (by decide)
      rw [Complex.I_sq]
      exact isIntegral_one.neg
    · exact (isAlgebraic_of_mem_rootSet (quartic_root hr hu)).isIntegral
  have : NumberField L := ⟨⟩
  let I : L := ⟨Complex.I,hiL⟩
  let R : L := ⟨r,hrL⟩
  let U : L := ⟨u,huL⟩
  let V : L := 3 * I * R / U
  have hU : U ≠ 0 := fun h => hu0 (congrArg L.val h)
  have hg : IntermediateField.adjoin ℚ ({I,U} : Set L) = ⊤ := by
    apply IntermediateField.map_injective L.val
    rw [IntermediateField.adjoin_map, Set.image_insert_eq, Set.image_singleton]
    change L = _
    ext x
    exact ⟨fun h => ⟨⟨x,h⟩,IntermediateField.mem_top,rfl⟩,fun ⟨y,_,h⟩ => h ▸ y.2⟩
  refine ⟨L, inferInstance, inferInstance, ⟨I,R,U,V,?_,?_,?_,?_,hg⟩,L.val,rfl,rfl,rfl⟩
  · apply L.val.injective
    simp [I]
  · apply L.val.injective
    simpa [R,map_ofNat] using hr
  · apply L.val.injective
    simp only [map_pow, map_add, map_mul, map_ofNat]
    exact hu
  · exact mul_div_cancel₀ _ hU

end UnitDistance.MixedTower.Base

