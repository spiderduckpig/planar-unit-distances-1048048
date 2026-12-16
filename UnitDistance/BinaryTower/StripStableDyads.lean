module

public import UnitDistance.BinaryTower.StripStableUnder

/-! The two base completions of residue sizes 16 and 32 and their
canonical embeddings into the dyadic completions of the quadratic field. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 440000

noncomputable section
open NumberField IsDedekindDomain
open scoped Classical NumberField
namespace UnitDistance.BinaryTower.DirectRelations
open Direct (A B)


open Direct (primeOf dyad4 dyad5 size_dyad4 size_dyad5 max_dyad4 max_dyad5)
open ProfileDirect.MarkStage.Transport
open UnitDistance.Local.AdicResidue

def lowerDyad : Fin 2 → HeightOneSpectrum (𝓞 A) :=
  ![⟨primeOf dyad4,max_dyad4.isPrime,Ideal.absNorm_eq_zero_iff.not.mp (by rw [size_dyad4]; decide)⟩,
    ⟨primeOf dyad5,max_dyad5.isPrime,Ideal.absNorm_eq_zero_iff.not.mp (by rw [size_dyad5]; decide)⟩]

variable (j : Fin 2)

abbrev SmallAdic := (lowerDyad j).adicCompletion A

theorem lower_norm : (lowerDyad j).asIdeal.absNorm = 2 ^ (4 + j.val) := by
  fin_cases j
  · exact size_dyad4
  · exact size_dyad5

theorem lower_card : Nat.card (Valued.ResidueField (SmallAdic j)) = 2 ^ (4+j.val) := by
  refine (completion_residue_card (𝓞 A) A (lowerDyad j)).trans ?_
  rw [← lower_norm,Ideal.absNorm_apply,Submodule.cardQuot_apply]

theorem dyad_extended :
    (lowerDyad j).asIdeal.map (algebraMap (𝓞 A) (𝓞 B)) = (dyads j).asIdeal := by
  fin_cases j <;> rfl

private theorem liesOver_map {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    (h : v.asIdeal.map (algebraMap (𝓞 K) (𝓞 L)) = w.asIdeal) : w.asIdeal.LiesOver v.asIdeal := by
  constructor
  have hw := w.isPrime
  apply v.isMaximal.eq_of_le (Ideal.comap_isPrime _ _).ne_top
  exact Ideal.map_le_iff_le_comap.mp h.le

scoped instance dyad_liesOver : (dyads j).asIdeal.LiesOver (lowerDyad j).asIdeal :=
  liesOver_map _ _ (dyad_extended j)

private theorem fixed_map {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    (h : v.asIdeal.map (algebraMap (𝓞 K) (𝓞 L)) = w.asIdeal) (τ : L ≃ₐ[K] L) :
    finitePlaceEquiv K L τ w = w := by
  apply HeightOneSpectrum.ext
  rw [finitePlaceEquiv_asIdeal,← h]
  change Ideal.map (RingOfIntegers.mapAlgEquiv τ).toRingEquiv.toRingHom _ = _
  rw [Ideal.map_map]
  congr 1
  apply RingHom.ext
  intro x
  exact (RingOfIntegers.mapAlgEquiv τ).commutes x

theorem dyad_fixed : mate (dyads j) = dyads j := by
  unfold mate
  exact fixed_map (lowerDyad j) (dyads j) (dyad_extended j) Direct.j

scoped instance smallAlgebra : Algebra (SmallAdic j) (Adic j) :=
  (Under.incl (lowerDyad j) (dyads j)).toAlgebra

scoped instance smallTower : IsScalarTower A (SmallAdic j) (Adic j) :=
  Under.incl_tower (lowerDyad j) (dyads j)

scoped instance smallSMul : ContinuousSMul (SmallAdic j) (Adic j) :=
  Under.incl_smul (lowerDyad j) (dyads j)

theorem smallFinite : FiniteDimensional (SmallAdic j) (Adic j) := inferInstance

end UnitDistance.BinaryTower.DirectRelations
