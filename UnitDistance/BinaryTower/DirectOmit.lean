module

public import UnitDistance.BinaryTower.DirectAux
public import UnitDistance.MixedTower.Relations.Away

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

/-! The compositum and omission argument of MixedTower.Relations.Away
with the uniform auxiliary extension. Any nonempty finite support in
a totally complex field can be reduced by one. -/

noncomputable section
open WithZero NumberField IsDedekindDomain
open scoped NumberField
open UnitDistance.MixedTower.Relations

namespace UnitDistance.BinaryTower.DirectRelations

open CategoryTheory
open UnitDistance.ArithmeticProP ClassFieldTower.Cohomology
open ClassFieldTower.Martinet.Shafarevich

open UnitDistance.MixedTower.Relations.Aux

variable (K L : Type) [Field K] [NumberField K] [IsTotallyComplex K]
variable [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

theorem omit_one (v : HeightOneSpectrum (𝓞 K))
    (hP : IsPGroup 2 Gal(L/K)) : Away K L v := by
  obtain ⟨F,hF,nF,aF,dF,hg,hcy,hPF,ho⟩ := make_aux v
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

theorem all_but_one (S : Finset (HeightOneSpectrum (𝓞 K))) (hv : S.Nonempty)
    (hmu : (primitiveRoots ((2 : ℕ+) : ℕ) K).Nonempty)
    (hP : IsPGroup 2 Gal(L/K))
    (hfin : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
      ChosenFinitePlaceIsUnramified (K := K) (L := L) v) :
    Finite (finiteKummerCoefficientH2Map K L (2 : ℕ+) hmu).hom.toAddMonoidHom.range ∧
      Nat.card (finiteKummerCoefficientH2Map K L (2 : ℕ+) hmu).hom.toAddMonoidHom.range ≤
        2 ^ (S.card - 1) := by
  classical
  obtain ⟨v,hv⟩ := hv
  have h := field_bound K L v (omit_one K L v hP) (S.erase v) hmu hP
    (fun w hw h' => hfin w (fun he => h' (Finset.mem_erase.mpr ⟨hw,he⟩)))
  rwa [Finset.card_erase_of_mem hv] at h

end UnitDistance.BinaryTower.DirectRelations
