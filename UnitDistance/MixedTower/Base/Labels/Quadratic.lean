module

public import UnitDistance.MixedTower.Local.Generation
public import UnitDistance.MixedTower.Relations.ArtinNorm
public import UnitDistance.MixedTower.Base.Frattini
public import UnitDistance.MixedTower.Groups.Family
public import UnitDistance.MixedTower.Relations.Odd

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-!
# Reading quadratic characters from local Artin lifts
-/

noncomputable section
namespace UnitDistance.MixedTower.Base.Labels
open scoped ValuativeRel
open LocalFieldTheory LocalClassFieldTheory IntermediateField UnitDistance.MixedTower.Local
open UnitDistance.Sqrt241.Relation UnitDistance.Multiquadratic

variable {K : Type} [Field K] 

local notation "Ω" => AlgebraicClosure K
local notation "G" => Gal(Ω/K)

def Reads (σ : G) (d : K) (e : ZMod 2) : Prop :=
  ∀ y : Ω, y^2 = algebraMap K Ω d → σ y = binarySign e * y

theorem reads_zero {σ : G} {d : K}
    (h : ∀ y : Ω, y^2 = algebraMap K Ω d → σ y = y) : Reads σ d 0 := by
  intro y hy
  simp [h y hy,binarySign,binarySignInteger]

theorem reads_one {σ : G} {d : K}
    (h : ∀ y : Ω, y^2 = algebraMap K Ω d → σ y ≠ y) : Reads σ d 1 := by
  intro y hy
  have hs : (σ y)^2 = y^2 := by rw [← map_pow,hy,σ.commutes]
  simpa [binarySign,binarySignInteger] using
    (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_left (h y hy)

variable [CharZero K]

theorem reads_mul {σ : G} {d d' : K} {e e' : ZMod 2}
    (h : Reads σ d e) (h' : Reads σ d' e') : Reads σ (d*d') (e+e') := by
  intro y hy
  let z := sqrtRoot d * sqrtRoot d'
  have hs : y^2 = z^2 := by
    rw [hy,map_mul,show z = _ * _ from rfl,mul_pow,sqrtRoot_sq,sqrtRoot_sq]
  have hz : σ z = binarySign (e+e') * z := by
    unfold z
    rw [map_mul,h _ (sqrtRoot_sq d),h' _ (sqrtRoot_sq d'),binarySign_add]
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he|he
  · rw [he,hz]
  · rw [he,map_neg,hz,mul_neg]

omit [CharZero K] in
theorem reads_square (σ : G) (x : K) : Reads σ (x^2) 0 := by
  apply reads_zero
  intro y hy
  rw [map_pow] at hy
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with h|h <;> rw [h] <;> simp

theorem reads_times_square {σ : G} {d : K} {e : ZMod 2} (h : Reads σ d e)
    {u : K} (hu : IsSquare u) : Reads σ (d*u) e := by
  obtain ⟨x,hx⟩ := hu
  rw [hx,← sq]
  simpa using reads_mul h (reads_square σ x)

omit [CharZero K] in
theorem reads_one_of_root {σ : G} {d : K}
    (h : σ (sqrtRoot d) ≠ sqrtRoot d) : Reads σ d 1 := by
  apply reads_one
  intro y hy
  have hs := hy.trans (sqrtRoot_sq d).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he|he <;> simp [he,h]

theorem Reads.fixes {σ : G} {d : K} (h : Reads σ d 0) :
    σ (sqrtRoot d) = sqrtRoot d := by simpa using h _ (sqrtRoot_sq d)

theorem Reads.fixed_iff {σ : G} {d : K} {e : ZMod 2} (h : Reads σ d e) (hd : d ≠ 0)
    (y : Ω) (hy : y^2 = algebraMap K Ω d) : σ y = y ↔ e = 0 := by
  have hy0 : y ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide)] at hy
    exact (map_ne_zero _).mpr hd hy.symm
  rw [h y hy,← binarySign_injective (E := Ω).eq_iff,binarySign_zero]
  exact mul_eq_right₀ hy0

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem reads_norm {σ : G} {d : K} {u : Kˣ} (hσ : HasArtin K σ u)
    (a b : K) (h : a^2 - d*b^2 = (u : K)) : Reads σ d 0 :=
  reads_zero fun _ hy => Relations.artin_fixes_of_norm hσ hy a b h

theorem reads_same {σ : G} {u : Kˣ} (hσ : HasArtin K σ u) (i : K) (hi : i^2 = -1) :
    Reads σ (u : K) 0 := reads_norm hσ 0 i (by rw [hi]; ring)

theorem dyadic_nontrivial {π : K} {D : Dyadic K π} (s : Lifts D) {d : K}
    (hd : ¬ IsSquare d) (ha : s.a (sqrtRoot d) = sqrtRoot d)
    (hb : s.b (sqrtRoot d) = sqrtRoot d) (hc : s.c (sqrtRoot d) = sqrtRoot d)
    (hf : s.f (sqrtRoot d) = sqrtRoot d) : False := by
  let E := IntermediateField.adjoin K ({sqrtRoot d} : Set Ω)
  let : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional (sqrtRoot_isIntegral d)
  let : Algebra.IsQuadraticExtension K E := { finrank_eq_two' := finrank_adjoin_sqrtRoot d hd }
  let : IsGalois K E := Algebra.IsQuadraticExtension.isGalois K E
  have hfix (σ : G) (h : σ (sqrtRoot d) = sqrtRoot d) : σ ∈ E.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    unfold E at hy
    induction hy using IntermediateField.adjoin_induction with
    | mem x hx => rwa [Set.mem_singleton_iff.mp hx]
    | algebraMap x => exact σ.commutes _
    | add x y _ _ hx hy => rw [map_add,hx,hy]
    | mul x y _ _ hx hy => rw [map_mul,hx,hy]
    | inv x _ hx => rw [map_inv₀,hx]
  exact s.no_quadratic E ((IsGalois.card_aut_eq_finrank K E).trans (finrank_adjoin_sqrtRoot d hd))
    (hfix _ ha) (hfix _ hb) (hfix _ hc) (hfix _ hf)

end UnitDistance.MixedTower.Base.Labels
