module

public import UnitDistance.MixedTower.Relations.Drop
public import UnitDistance.Sqrt241.Relation.KummerCount

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 2200000

/-!
# One fewer Kummer coordinate

Based on the support factorization in Sqrt241.Relation.KummerCount and
the image comparison in RationalFiniteKummerReduction. Here the input
S is the set of places retained. The additional place v need not be
unramified.
-/

noncomputable section
open CategoryTheory NumberField IsDedekindDomain
open scoped NumberField TensorProduct
open UnitDistance.ArithmeticProP ClassFieldTower.Cohomology
open ClassFieldTower.Martinet.Shafarevich
open UnitDistance.Sqrt241.Relation

namespace UnitDistance.MixedTower.Relations

private theorem kummer_two (G : Type) [Group G]
    (x : groupCohomology (Rep.trivial ℤ G (ULift.{0} (ZMod 2))) 2) : 2 • x = 0 := by
  refine groupCohomology.H2_induction_on
    (A := Rep.trivial ℤ G (ULift.{0} (ZMod 2))) (C := fun y => 2 • y = 0) x ?_
  intro c
  have hc : 2 • c = 0 := by
    apply Subtype.ext
    funext a
    apply ULift.ext
    change (2 : ℕ) • (c.1 a).down = 0
    simp only [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rw [← map_nsmul, hc, map_zero]

private theorem range_finite_card_le_of_kernel
    {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : A →+ C) (hker : f.ker ≤ g.ker) [Finite f.range] :
    Finite g.range ∧ Nat.card g.range ≤ Nat.card f.range := by
  have hk : f.ker ≤ g.rangeRestrict.ker := by
    simpa only [AddMonoidHom.ker_rangeRestrict] using hker
  let q : A ⧸ f.ker →+ g.range := QuotientAddGroup.lift f.ker g.rangeRestrict hk
  have hq : Function.Surjective q :=
    QuotientAddGroup.lift_surjective_of_surjective f.ker g.rangeRestrict
      g.rangeRestrict_surjective hk
  let e := (QuotientAddGroup.quotientKerEquivRange f).symm
  have hsurj : Function.Surjective (fun x : f.range => q (e x)) := hq.comp e.surjective
  exact ⟨Finite.of_surjective _ hsurj,Nat.card_le_card_of_surjective _ hsurj⟩

variable (K L : Type) [Field K] [NumberField K]
variable [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

local instance kummerCountIdeleAction :
    MulDistribMulAction Gal(L/K) (RelativeIdeleGroup K L) :=
  RelativeIdeleGroup.relativeIdeleMulDistribMulAction K L
local instance kummerCountSupportedAction (S : Finset (HeightOneSpectrum (𝓞 K))) :
    MulDistribMulAction Gal(L/K)
      (relativeIdeleLocalTensorDecompositionSupportedSubgroup (K := K) (L := L) S) :=
  relativeIdeleLocalTensorDecompositionSupportedSubgroupAction (K := K) (L := L) S
local instance kummerCountTensorAction (v : HeightOneSpectrum (𝓞 K)) :
    MulDistribMulAction Gal(L/K) (v.adicCompletion K ⊗[K] L)ˣ :=
  scalarTensorUnitsAction (K := K) (L := L) (A := v.adicCompletion K)


def Away (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∀ x : groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2, 2 • x = 0 →
    (∀ w : HeightOneSpectrum (𝓞 K), w ≠ v →
      (fieldUnitsTensorH2 K L (w.adicCompletion K)).hom x = 0) → x = 0

theorem field_bound (v₀ : HeightOneSpectrum (𝓞 K)) (hd : Away K L v₀)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hmu : (primitiveRoots ((2 : ℕ+) : ℕ) K).Nonempty) (hP : IsPGroup 2 Gal(L/K))
    (hfin : ∀ v : HeightOneSpectrum (𝓞 K), v ≠ v₀ → v ∉ S →
      ChosenFinitePlaceIsUnramified (K := K) (L := L) v) :
    Finite (finiteKummerCoefficientH2Map K L (2 : ℕ+) hmu).hom.toAddMonoidHom.range ∧
      Nat.card (finiteKummerCoefficientH2Map K L (2 : ℕ+) hmu).hom.toAddMonoidHom.range ≤
        2 ^ S.card := by
  have hlocal := finiteKummerSPlaceH2Localization_range_finite_natCard_le
    K L S (2 : ℕ+) hmu hP
  let := hlocal.1
  let f := finiteKummerSPlaceH2Localization K L S (2 : ℕ+) hmu
  let g := (finiteKummerCoefficientH2Map K L (2 : ℕ+) hmu).hom.toAddMonoidHom
  suffices hs : f.ker ≤ g.ker by
    have H := range_finite_card_le_of_kernel f g hs
    exact ⟨H.1, H.2.trans hlocal.2⟩
  intro x hx
  change finiteKummerSPlaceH2Localization K L S (2 : ℕ+) hmu x = 0 at hx
  change (finiteKummerCoefficientH2Map K L (2 : ℕ+) hmu).hom x = 0
  apply hd
  · rw [← map_nsmul]
    exact (congrArg (finiteKummerCoefficientH2Map K L (2 : ℕ+) hmu).hom
      (kummer_two Gal(L/K) x)).trans (map_zero _)
  intro v hv₀
  let C := groupCohomology.functor ℤ Gal(L/K) 2
  let y := (C.map (finiteKummerSSupportedIdeleRepHom K L S (2 : ℕ+) hmu)).hom x
  have hf := congrArg (fun f => (C.map f).hom x)
    (kummerSupported_tensor_factor K L S hmu v)
  simp only [Functor.map_comp] at hf
  change (ideleFiniteH2 K L v).hom
      ((C.map (supportedIdeleInclusionRepHom K L S)).hom y) =
    (fieldUnitsTensorH2 K L (v.adicCompletion K)).hom
      ((finiteKummerCoefficientH2Map K L (2 : ℕ+) hmu).hom x) at hf
  rw [← hf]
  by_cases hv : v ∈ S
  · have hz := congrFun hx ⟨v, hv⟩
    change supportedSPlaceH2Localization K L S y ⟨v, hv⟩ = 0 at hz
    rw [supportedIdeleH2_localization_eq K L S y ⟨v, hv⟩] at hz
    exact hz
  · exact supportedIdeleH2_finite_eq_zero_of_unramified K L S v hv (hfin v hv₀ hv) y

end UnitDistance.MixedTower.Relations
