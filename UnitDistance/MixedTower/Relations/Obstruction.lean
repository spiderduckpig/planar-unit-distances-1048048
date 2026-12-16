module

public import UnitDistance.MixedTower.Relations.ArtinNorm
public import UnitDistance.MixedTower.Relations.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Local obstruction to triangular lifts

With u a nonsquare, every binary character of the stabilizer
of √u has identical values on an Artin lift of u (if it is in
that stabilizer) and on its conjugate. No transfer formula is needed.
-/

noncomputable section
namespace UnitDistance.MixedTower.Relations
open scoped ValuativeRel
open LocalFieldTheory

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CharZero K]

theorem artin_conjugate {u : Kˣ} {r : AlgebraicClosure K}
    (hr : r^2 = algebraMap K _ (u : K))
    (τ σ : Gal(AlgebraicClosure K/K)) (hτ : τ r = -r) (hσ : σ r = r)
    (ha : Local.HasArtin K σ u)
    (χ : Gal(AlgebraicClosure K/K) → ZMod 2) (hc : Continuous χ)
    (hadd : ∀ g h : Gal(AlgebraicClosure K/K), g r = r → h r = r → χ (g*h) = χ g + χ h) :
    χ σ = χ (τ⁻¹ * (σ * τ)) := by
  by_contra hne
  have hr0 : r ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : 2 ≠ 0)] at hr
    exact u.ne_zero ((algebraMap K _).injective (hr.symm.trans (map_zero _).symm))
  obtain ⟨y,a,b,hb,hy,hm⟩ := moved_norm hr hr0 τ σ hτ hσ χ hc hadd hne
  apply hm
  apply artin_fixes_of_norm ha hy (a/b) (1/b)
  field_simp
  ring

end UnitDistance.MixedTower.Relations
