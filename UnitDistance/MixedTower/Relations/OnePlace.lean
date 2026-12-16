module

public import UnitDistance.FiniteCyclicFinitePlaceH2
public import UnitDistance.TotallyComplexFieldUnitsH2
public import UnitDistance.FiniteTensorTowerDetection
public import UnitDistance.Upstream.Yamaguchi.SawinTotallyRealTowers.UnramifiedProPRelationRank.Kummer.FiniteKummerSPlaceCardinality

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 2500000

/-!
# Dropping one finite place in cyclic degree-two cohomology

For a totally complex base the global Artin product has trivial
infinite coordinates. Thus the cyclic field-unit classes are detected
even if we omit a specified finite place.
-/

noncomputable section
open CategoryTheory NumberField IsDedekindDomain
open scoped NumberField TensorProduct BigOperators IsMulCommutative
open GlobalClassFieldTheory.Reciprocity GlobalClassFieldTheory.ClassFieldAxiom
open UnitDistance.ArithmeticProP ClassFieldTower.Cohomology

namespace UnitDistance.MixedTower.Relations

variable (K L : Type) [Field K] [NumberField K] [IsTotallyComplex K]
variable [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
variable [IsAbelianGalois K L]

theorem local_norm_of_others (v : HeightOneSpectrum (𝓞 K)) (x : Kˣ)
    (hf : ∀ w : HeightOneSpectrum (𝓞 K), w ≠ v →
      IdeleGroup.finiteComponent w (IdeleGroup.principalIdele K x) ∈
        chosenFinitePlaceLocalNormSubgroup (K := K) (L := L) w) :
    IdeleGroup.finiteComponent v (IdeleGroup.principalIdele K x) ∈
        chosenFinitePlaceLocalNormSubgroup (K := K) (L := L) v := by
  have hi (w : InfinitePlace K) :
      chosenInfinitePlaceArtinMonoidHom (K := K) (L := L) w
        (IdeleGroup.infiniteComponent w (IdeleGroup.principalIdele K x)) = 1 := by
    unfold chosenInfinitePlaceArtinMonoidHom infinitePlaceArtinMonoidHomOfPlace
    rw [dite_eq_left (chosenInfinitePlace_isUnramified_of_totallyComplex K L w)]
    rfl
  have h (w : HeightOneSpectrum (𝓞 K)) (hw : w ≠ v) :
      chosenFinitePlaceArtinMonoidHom (K := K) (L := L) w
        (IdeleGroup.finiteComponent w (IdeleGroup.principalIdele K x)) = 1 := by
    change IdeleGroup.finiteComponent w (IdeleGroup.principalIdele K x) ∈
      (chosenFinitePlaceArtinMonoidHom (K := K) (L := L) w).ker
    rw [chosenFinitePlaceArtinMonoidHom_ker]
    exact hf w hw
  have hp := chosenLocalArtin_product_principalIdele (K := K) (L := L) x
  rw [Finset.prod_eq_one (fun w _ => hi w), one_mul, finprod_eq_single _ v h] at hp
  rw [← chosenFinitePlaceArtinMonoidHom_ker]
  exact hp

theorem cyclic_detection [IsCyclic Gal(L/K)] (v : HeightOneSpectrum (𝓞 K))
    (x : groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2)
    (hx : ∀ w : HeightOneSpectrum (𝓞 K), w ≠ v →
      (fieldUnitsTensorH2 K L (w.adicCompletion K)).hom x = 0) :
    x = 0 := by
  let : CommGroup Gal(L/K) := IsCyclic.commGroup
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  obtain ⟨b,rfl⟩ := exists_fieldScalarUnitH2 K L g hg x
  have hf (w : HeightOneSpectrum (𝓞 K)) (hw : w ≠ v) :
      IdeleGroup.finiteComponent w (IdeleGroup.principalIdele K b) ∈
        chosenFinitePlaceLocalNormSubgroup (K := K) (L := L) w := by
    rw [← finitePlaceLocalTensorNorm_range_eq_chosenLocalNormSubgroup]
    exact (fieldScalarUnitH2_tensor_eq_zero_iff_norm K L
      (w.adicCompletion K) g hg b).mp (hx w hw)
  apply (fieldScalarUnitH2_eq_zero_iff_norm K L g hg b).mpr
  change b ∈ globalFieldNormSubgroup K L
  rw [hasseNormPrinciple_cyclic K L]
  change IdeleGroup.principalIdele K b ∈ allPlaceLocalNormCondition (K := K) (L := L)
  refine ⟨Subgroup.mem_iInf.mpr ?_, Subgroup.mem_iInf.mpr ?_⟩
  · intro w
    rcases eq_or_ne w v with rfl|hw
    · exact local_norm_of_others K L w b hf
    · exact hf w hw
  · intro w
    change IdeleGroup.infiniteComponent w (IdeleGroup.principalIdele K b) ∈
      infiniteTensorNormSubgroup (K := K) (L := L) w
    rw [← chosenInfinitePlaceArtinMonoidHom_ker]
    unfold chosenInfinitePlaceArtinMonoidHom infinitePlaceArtinMonoidHomOfPlace
    rw [dite_eq_left (chosenInfinitePlace_isUnramified_of_totallyComplex K L w)]
    exact MonoidHom.mem_ker.mpr rfl

end UnitDistance.MixedTower.Relations
