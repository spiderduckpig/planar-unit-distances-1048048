module

public import UnitDistance.MixedTower.Relations.Five
public import UnitDistance.MixedTower.Relations.Count
public import UnitDistance.Upstream.Yamaguchi.SawinTotallyRealTowers.GaloisPCompositum

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 2400000

/-!
# A bound with one place removed for all finite stages

The auxiliary quadratic field is used only in a compositum. In particular
its ramification away from the selected place is irrelevant.
The embedding construction follows Sqrt241.Relation.ImaginaryB.
-/

noncomputable section
open CategoryTheory NumberField IsDedekindDomain
open scoped NumberField
open UnitDistance.ArithmeticProP ClassFieldTower.Cohomology
open ClassFieldTower.Martinet.Shafarevich

namespace UnitDistance.MixedTower.Relations

namespace Aux

variable (B K : Type) [Field B] [NumberField B] [Field K] [NumberField K] [Algebra B K] [FiniteDimensional B K]
  [IsGalois B K]

/-- A chosen embedding into the fixed algebraic closure of `B`. -/
def embed : K →ₐ[B] AlgebraicClosure B := IsAlgClosed.lift

/-- The image of `K` in `AlgebraicClosure B`, a finite Galois intermediate field. -/
def finiteImage : FiniteGaloisIntermediateField B (AlgebraicClosure B) := by
  let f := embed B K
  exact { toIntermediateField := f.fieldRange
          finiteDimensional := f.equivFieldRange.toLinearEquiv.finiteDimensional
          isGalois := IsGalois.of_algEquiv f.equivFieldRange }

instance finiteImage_numberField : NumberField (finiteImage B K) :=
  NumberField.of_module_finite B (finiteImage B K)

/-- `K` is equivalent to its image. -/
def finiteImageEquiv : K ≃ₐ[B] finiteImage B K :=
  (embed B K).equivFieldRange

theorem finiteImage_isPGroup {p : ℕ} (h : IsPGroup p (K ≃ₐ[B] K)) :
    IsPGroup p (finiteImage B K ≃ₐ[B] finiteImage B K) :=
  h.of_equiv (AlgEquiv.autCongr (finiteImageEquiv B K))

end Aux

open Aux

variable (K L : Type) [Field K] [NumberField K] [IsTotallyComplex K]
variable [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

theorem away (v : HeightOneSpectrum (𝓞 K)) (hv : Ideal.absNorm v.asIdeal = 5)
    (hP : IsPGroup 2 Gal(L/K)) : Away K L v := by
  obtain ⟨F,hF,nF,aF,dF,hg,hcy,hPF,ho⟩ := exists_aux v hv
  let N := finiteImage K L ⊔ finiteImage K F
  have : NumberField N := NumberField.of_module_finite K _
  have : IsGalois K N := N.isGalois
  let e : L →ₐ[K] N :=
    (IntermediateField.inclusion (show (finiteImage K L).toIntermediateField ≤
       N.toIntermediateField from le_sup_left)).comp (finiteImageEquiv K L).toAlgHom
  let : Algebra L N := e.toRingHom.toAlgebra
  have : IsScalarTower K L N := IsScalarTower.of_algebraMap_eq (fun a => (e.commutes a).symm)
  let eF : F →ₐ[K] N :=
    (IntermediateField.inclusion (show (finiteImage K F).toIntermediateField ≤
       N.toIntermediateField from le_sup_right)).comp (finiteImageEquiv K F).toAlgHom
  let : Algebra F N := eF.toRingHom.toAlgebra
  have : IsScalarTower K F N := IsScalarTower.of_algebraMap_eq (fun a => (eF.commutes a).symm)
  have hPN : IsPGroup 2 Gal(N/K) := by
    apply ClassFieldTower.Sawin.isPGroup_galois_sup
    · exact finiteImage_isPGroup K L hP
    · exact finiteImage_isPGroup K F hPF
  intro x ht hx
  apply finiteGaloisTowerUnitsH2Inflation_injective K L N
  rw [map_zero]
  apply detection K F N v ho hPN
  · rw [← map_nsmul, ht, map_zero]
  · intro w hw
    exact (finiteFieldUnitsTensor_inflation_eq_zero_iff K L N w x).mpr (hx w hw)

theorem six (S : Finset (HeightOneSpectrum (𝓞 K))) (hS : S.card = 7)
    (hv : ∃ v ∈ S, Ideal.absNorm v.asIdeal = 5)
    (hmu : (primitiveRoots ((2 : ℕ+) : ℕ) K).Nonempty)
    (hP : IsPGroup 2 Gal(L/K))
    (hfin : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
      ChosenFinitePlaceIsUnramified (K := K) (L := L) v) :
    Finite (finiteKummerCoefficientH2Map K L (2 : ℕ+) hmu).hom.toAddMonoidHom.range ∧
      Nat.card (finiteKummerCoefficientH2Map K L (2 : ℕ+) hmu).hom.toAddMonoidHom.range ≤
        2 ^ 6 := by
  classical
  obtain ⟨v,hv,h5⟩ := hv
  have h := field_bound K L v (away K L v h5 hP) (S.erase v) hmu hP
    (fun w hw h' => hfin w (fun he => h' (Finset.mem_erase.mpr ⟨hw,he⟩)))
  rwa [Finset.card_erase_of_mem hv, hS] at h

end UnitDistance.MixedTower.Relations
