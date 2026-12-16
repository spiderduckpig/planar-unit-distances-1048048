module

public import UnitDistance.MixedTower.Relations.OnePlace
import Mathlib.Tactic.FinCases

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000

/-!
# Dropping one finite place for two-torsion in an arbitrary finite 2-extension

It suffices that a cyclic subextension supplies one nonzero local class
of order two. On restricting to that subextension the possible exceptional
component disappears. We can then descend by inflation and apply the
cyclic norm argument.
-/

noncomputable section
open CategoryTheory NumberField IsDedekindDomain
open scoped NumberField TensorProduct
open UnitDistance.ArithmeticProP ClassFieldTower.Cohomology
open ClassFieldTower.Martinet.Shafarevich

namespace UnitDistance.MixedTower.Relations

private theorem two {A : Type} [AddCommGroup A] [Finite A]
    (card : Nat.card {a : A // 2 • a = 0} ≤ 2)
    {x y : A} (hx : 2 • x = 0) (hy : 2 • y = 0) (hne : y ≠ 0) :
    x = 0 ∨ x = y := by
  by_contra! h
  let f : Fin 3 → {a : A // 2 • a = 0} := ![⟨0,by simp⟩,⟨x,hx⟩,⟨y,hy⟩]
  have hinj : Function.Injective f := by
    intro i j he
    have e := congrArg Subtype.val he
    fin_cases i <;> fin_cases j <;> simp [f] at e ⊢ <;> grind
  have hle := (Nat.card_le_card_of_injective f hinj).trans card
  simp at hle

variable (K F L : Type) [Field K] [Field F] [Field L]
variable [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L]

theorem res_inf [Normal K F] (x : groupCohomology (Rep.ofAlgebraAutOnUnits K F) 2) :
    (finiteGaloisTowerUnitsH2Restriction K F L).hom
      ((finiteGaloisTowerUnitsH2Inflation K F L).hom x) = 0 := by
  have he : finiteGaloisTowerUnitsH2Inflation K F L ≫
      finiteGaloisTowerUnitsH2Restriction K F L = 0 := by
    unfold finiteGaloisTowerUnitsH2Restriction finiteGaloisTowerUnitsH2Inflation
    rw [← groupCohomology.map_comp]
    apply groupCohomology.map_eq_zero
    ext σ a
    apply (algebraMap F L).injective
    exact ((σ.restrictScalars K).restrictNormal_commutes F a).trans (σ.commutes a)
  exact ConcreteCategory.congr_hom he x

variable [NumberField K] [NumberField F] [NumberField L]
variable [FiniteDimensional K F] [FiniteDimensional K L] [IsGalois K L]

/-- A cyclic auxiliary field with a certified local obstruction. -/
def Obstruction (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∃ y : groupCohomology (Rep.ofAlgebraAutOnUnits K F) 2,
    2 • y = 0 ∧ (fieldUnitsTensorH2 K F (v.adicCompletion K)).hom y ≠ 0

theorem detection [IsTotallyComplex K] [IsAbelianGalois K F] [IsCyclic Gal(F/K)]
    (v : HeightOneSpectrum (𝓞 K)) (hv : Obstruction K F v)
    (hP : IsPGroup 2 Gal(L/K))
    (x : groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2) (ht : 2 • x = 0)
    (hx : ∀ w : HeightOneSpectrum (𝓞 K), w ≠ v →
      (fieldUnitsTensorH2 K L (w.adicCompletion K)).hom x = 0) : x = 0 := by
  let i := (finiteGaloisTowerUnitsH2Inflation K F L).hom
  let r := (finiteGaloisTowerUnitsH2Restriction K F L).hom
  let e := (fieldUnitsTensorH2 K L (v.adicCompletion K)).hom
  obtain ⟨y,hy,hne⟩ := hv
  have hne' : e (i y) ≠ 0 := fun he =>
    hne ((finiteFieldUnitsTensor_inflation_eq_zero_iff K F L v y).mp he)
  have hxy : e x = 0 ∨ e x = e (i y) := by
    let := (finitePGroupFinitePlaceFieldUnitsH2_finite_isAddCyclic K L 2 hP v).1
    exact two (finitePGroupFinitePlaceFieldUnitsH2_torsion_natCard_le K L 2 hP v 2 (by decide))
      (by rw [← map_nsmul, ht, map_zero])
      (by rw [← map_nsmul, ← map_nsmul, hy, map_zero, map_zero]) hne'
  have hr : r x = 0 := by
    have : IsTotallyComplex F := isTotallyComplex_of_algebra K F
    have : FiniteDimensional F L := FiniteDimensional.right K F L
    have : IsGalois F L := IsGalois.tower_top_of_isGalois K F L
    have hP' : IsPGroup 2 Gal(L/F) :=
      hP.of_injective (AlgEquiv.restrictScalarsHom K) (by
        intro a b hab
        ext z
        exact congrArg (fun σ : Gal(L/K) => σ z) hab)
    apply fieldUnitsH2_eq_zero_of_finite_localizations F L hP'
    intro w
    by_cases hw : finitePlaceBelow (K := K) w = v
    · rcases hxy with h|h
      · exact finiteFieldUnitsTensorRestriction_eq_zero_of_eq_zero K F L v ⟨w,hw⟩ x h
      · have h0 := finiteFieldUnitsTensorRestriction_eq_zero_of_eq_zero K F L v ⟨w,hw⟩
          (x - i y) (by change e (x - i y) = 0; rw [map_sub, h, sub_self])
        rw [map_sub, show (finiteGaloisTowerUnitsH2Restriction K F L).hom (i y) = 0 from
          res_inf K F L y, sub_zero] at h0
        exact h0
    · exact finiteFieldUnitsTensorRestriction_eq_zero_of_eq_zero K F L
        _ ⟨w,rfl⟩ x (hx _ hw)
  obtain ⟨a,ha⟩ := finiteGaloisTowerUnitsH2Restriction_ker_le_inflation_range K F L hr
  have ha0 : a = 0 := by
    apply cyclic_detection K F v
    intro w hw
    apply (finiteFieldUnitsTensor_inflation_eq_zero_iff K F L w a).mp
    rw [ha]
    exact hx w hw
  rw [← ha, ha0, map_zero]

end UnitDistance.MixedTower.Relations
