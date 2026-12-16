module

public import UnitDistance.BinaryTower.DirectNonnorm
public import UnitDistance.MixedTower.Relations.Five

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

/-! Supply the local obstruction needed by MixedTower.Relations.detection
without a hypothesis on the norm of the omitted place. The tensor-norm
and cyclic-cohomology proof follows MixedTower.Relations.Five. -/

noncomputable section
open WithZero NumberField IsDedekindDomain
open scoped NumberField
open UnitDistance.MixedTower.Relations

namespace UnitDistance.BinaryTower.DirectRelations

open CategoryTheory
open scoped TensorProduct
open UnitDistance.ArithmeticProP ClassFieldTower.Cohomology
open UnitDistance.KummerInvariant

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
variable [Algebra K F] [FiniteDimensional K F] [IsGalois K F] [IsCyclic Gal(F/K)]

theorem aux_nonzero {π : K} {r : F} (h : Root K F π r)
    (hd : Module.finrank K F = 2)
    (v : HeightOneSpectrum (𝓞 K))
    (hπ : v.valuation K π = WithZero.exp (-1 : ℤ)) :
    Obstruction K F v := by
  let : CommGroup Gal(F/K) := IsCyclic.commGroup
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Gal(F/K))
  obtain ⟨b,hb⟩ := global_non_norm K v hπ
  let f := Rep.FiniteCyclicGroup.groupCohomologyπEven (Rep.ofAlgebraAutOnUnits K F)
    g hg 2 (by decide)
  refine ⟨f (fieldScalarUnitFixed K F g b), ?_, ?_⟩
  · have hsq : 2 • fieldScalarUnitFixed K F g b =
        fieldScalarUnitFixed K F g (b^2) := by
      rw [two_nsmul]
      apply Subtype.ext
      apply Units.ext
      change algebraMap K F (b : K) * algebraMap K F (b : K) = algebraMap K F ((b^2 : Kˣ) : K)
      rw [Units.val_pow_eq_pow_val, map_pow, pow_two]
    rw [← map_nsmul, hsq]
    apply (fieldScalarUnitH2_eq_zero_iff_norm K F g hg _).mpr
    refine ⟨Units.map (algebraMap K F).toMonoidHom b,Units.ext ?_⟩
    change Algebra.norm K (algebraMap K F (b : K)) = ((b^2 : Kˣ) : K)
    rw [Algebra.norm_algebraMap, hd, Units.val_pow_eq_pow_val]
  · intro hz
    obtain ⟨u, hu⟩ := (fieldScalarUnitH2_tensor_eq_zero_iff_norm K F
      (v.adicCompletion K) g hg b).mp hz
    obtain ⟨x,y,hxy⟩ := h.tensor_norm hd (u : v.adicCompletion K ⊗[K] F)
    apply hb x y
    rw [← hxy]
    exact congrArg Units.val hu

theorem make_aux (v : HeightOneSpectrum (𝓞 K)) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra K E)
      (_ : FiniteDimensional K E) (_ : IsAbelianGalois K E) (_ : IsCyclic Gal(E/K)),
      IsPGroup 2 Gal(E/K) ∧ Obstruction K E v := by
  obtain ⟨π,hπ⟩ := v.valuation_exists_uniformizer K
  have hns := pi_nonsquare _ hπ
  have : Fact (Nonsquare π) := ⟨fun s hs => hns ⟨s,hs.symm.trans (sq s)⟩⟩
  let E := Extension π
  have hd : Module.finrank K E = 2 := relative_finrank _
  have : Algebra.IsQuadraticExtension K E := ⟨hd⟩
  have : IsAbelianGalois K E := IsAbelianGalois.of_isCyclic K E
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, IsPGroup.of_card (n := 1) ?_, ?_⟩
  · rw [IsGalois.card_aut_eq_finrank, hd, pow_one]
  · have hr : Root K E π QuadraticAlgebra.omega := by
      refine ⟨hns, ?_, ?_⟩
      · rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_zero, zero_mul,
          add_zero]
      · intro z
        refine ⟨z.re,z.im,?_⟩
        simpa only [Algebra.smul_def, mul_one] using
          (QuadraticAlgebra.re_smul_add_im_smul z).symm
    exact aux_nonzero hr hd v hπ

end UnitDistance.BinaryTower.DirectRelations
