/-
The local instance setup and the subtraction lemma are adapted from
Naganori Yamaguchi, SawinTotallyRealTowers, commit
3a455e1aa9140dbbe7b7d68f508392a69c86d0f4, Apache-2.0.
See third-party/yamaguchi. Modified to expose a single odd-place inertia
test using the local namespace and the project's import paths.
-/
module

public import UnitDistance.MixedTower.Relations.Units
public import UnitDistance.Upstream.Yamaguchi.SawinTotallyRealTowers.UnramifiedProPRelationRank.Radical.FiniteSupportInertiaCorrection

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 2200000

/-!
# Uniqueness of the nonzero mod-two character on tame inertia

Apply local reciprocity to the unit of the preceding lemma.
-/

open NumberField IsDedekindDomain
open scoped NumberField Topology

noncomputable section
namespace UnitDistance.MixedTower.Relations
open ClassFieldTower.Martinet.Shafarevich
open ClassFieldTower.ProP GlobalClassFieldTheory.Reciprocity LocalClassFieldTheory

variable (F : Type) [Field F] [NumberField F]
variable (n : ℕ+) [Fact (n : ℕ).Prime]

local instance finiteSupportInertiaCorrectionTopology : TopologicalSpace (ZMod (n : ℕ)) := ⊥
local instance finiteSupportInertiaCorrectionDiscrete : DiscreteTopology (ZMod (n : ℕ)) :=
  discreteTopology_bot _
local instance finiteSupportInertiaCorrectionValuative (v : HeightOneSpectrum (𝓞 F)) :
    ValuativeRel (v.adicCompletion F) := finitePlaceAdicCompletionValuativeRel F v
local instance finiteSupportInertiaCorrectionLocalField (v : HeightOneSpectrum (𝓞 F)) :
    IsNonarchimedeanLocalField (v.adicCompletion F) :=
  finitePlaceAdicCompletionIsNonarchimedeanLocalField F v
local instance finiteSupportInertiaCorrectionH1Module
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Module (ZMod (n : ℕ)) (ContinuousH1ZMod (p := (n : ℕ)) (G := G)) :=
  continuousH1ZModModule
local instance finiteSupportInertiaCorrectionH1AddCommGroup
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    AddCommGroup (ContinuousH1ZMod (p := (n : ℕ)) (G := G)) :=
  ContinuousAddMonoidHom.instAddCommGroup (Additive G) (ZMod (n : ℕ))

local instance finiteSupportInertiaCorrectionPairingDualAddCommGroup
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    AddCommGroup
      (Module.Dual (ZMod (n : ℕ))
        (absolutePowerClassModP K (n : ℕ))) := by
  letI : AddCommGroup (absolutePowerClassModP K (n : ℕ)) :=
    (absolutePowerClassModP K (n : ℕ)).isAddCommGroup
  letI : Module (ZMod (n : ℕ))
      (absolutePowerClassModP K (n : ℕ)) :=
    (absolutePowerClassModP K (n : ℕ)).isModule
  letI : Semiring (ZMod (n : ℕ)) :=
    (inferInstance : CommRing (ZMod (n : ℕ))).toCommSemiring.toSemiring
  letI : Module (ZMod (n : ℕ)) (ZMod (n : ℕ)) := Semiring.toModule
  letI : SMulCommClass (ZMod (n : ℕ)) (ZMod (n : ℕ))
      (ZMod (n : ℕ)) :=
    ⟨fun r s x => by
      change r * (s * x) = s * (r * x)
      ac_rfl⟩
  exact @LinearMap.addCommGroup
    (ZMod (n : ℕ)) (ZMod (n : ℕ))
    (absolutePowerClassModP K (n : ℕ)) (ZMod (n : ℕ))
    _ _ _ _ (absolutePowerClassModP K (n : ℕ)).isModule
    Semiring.toModule (RingHom.id (ZMod (n : ℕ)))

local instance finiteSupportInertiaCorrectionPairingDualAddZeroClass
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    AddZeroClass
      (Module.Dual (ZMod (n : ℕ))
        (absolutePowerClassModP K (n : ℕ))) :=
  (inferInstance : AddCommGroup
    (Module.Dual (ZMod (n : ℕ))
      (absolutePowerClassModP K (n : ℕ)))).toAddGroup.toAddZeroClass

private theorem localReciprocityUnitCharacter_sub_eq_one
    (v : HeightOneSpectrum (𝓞 F))
    (chi psi : ContinuousH1ZMod (p := (n : ℕ))
      (G := Field.absoluteGaloisGroup (v.adicCompletion F)))
    (a : (v.adicCompletion F)ˣ)
    (h : localReciprocityUnitCharacter (v.adicCompletion F) (n : ℕ) chi a =
      localReciprocityUnitCharacter (v.adicCompletion F) (n : ℕ) psi a) :
    localReciprocityUnitCharacter (v.adicCompletion F) (n : ℕ) (chi - psi) a = 1 := by
  apply Multiplicative.toAdd.injective
  let qa : absolutePowerClassModP (v.adicCompletion F) (n : ℕ) :=
    Additive.ofMul (QuotientGroup.mk'
      (powMonoidHom (n : ℕ) : (v.adicCompletion F)ˣ →* (v.adicCompletion F)ˣ).range a)
  change localReciprocityH1PowerClassPairing (v.adicCompletion F) (n : ℕ) (chi - psi)
    qa = 0
  rw [map_sub]
  change localReciprocityH1PowerClassPairing (v.adicCompletion F) (n : ℕ) chi qa -
    localReciprocityH1PowerClassPairing (v.adicCompletion F) (n : ℕ) psi qa = 0
  have hchi : localReciprocityH1PowerClassPairing (v.adicCompletion F) (n : ℕ) chi qa =
      (localReciprocityAbelianCharacter (v.adicCompletion F) (n : ℕ) chi
        (absoluteLocalArtinMap (v.adicCompletion F) a)).toAdd := by
    simpa only [qa] using
      localReciprocityH1PowerClassPairing_mk (v.adicCompletion F) (n : ℕ) chi a
  have hpsi : localReciprocityH1PowerClassPairing (v.adicCompletion F) (n : ℕ) psi qa =
      (localReciprocityAbelianCharacter (v.adicCompletion F) (n : ℕ) psi
        (absoluteLocalArtinMap (v.adicCompletion F) a)).toAdd := by
    simpa only [qa] using
      localReciprocityH1PowerClassPairing_mk (v.adicCompletion F) (n : ℕ) psi a
  rw [hchi, hpsi]
  have hvalue := congrArg Multiplicative.toAdd h
  change
    (localReciprocityAbelianCharacter (v.adicCompletion F) (n : ℕ) chi
      (absoluteLocalArtinMap (v.adicCompletion F) a)).toAdd =
    (localReciprocityAbelianCharacter (v.adicCompletion F) (n : ℕ) psi
      (absoluteLocalArtinMap (v.adicCompletion F) a)).toAdd at hvalue
  exact sub_eq_zero.mpr hvalue

theorem ramified_eq (v : HeightOneSpectrum (𝓞 F)) (h2 : (2 : 𝓞 F) ∉ v.asIdeal)
    (χ ψ : finitePlaceAbsoluteDecompositionGroup F v →ₜ* Multiplicative (ZMod ((2 : ℕ+) : ℕ)))
    (hχ : ¬ ∀ σ : finitePlaceAbsoluteInertiaSubgroup F v, χ σ.1 = 1)
    (hψ : ¬ ∀ σ : finitePlaceAbsoluteInertiaSubgroup F v, ψ σ.1 = 1) :
    ∀ σ : finitePlaceAbsoluteInertiaSubgroup F v, χ σ.1 = ψ σ.1 := by
  obtain ⟨u, _, hu⟩ := detect_unit F v h2
  let eval := fun ξ : finitePlaceAbsoluteDecompositionGroup F v →ₜ* Multiplicative (ZMod ((2 : ℕ+) : ℕ)) =>
    localReciprocityUnitCharacter (v.adicCompletion F) ((2 : ℕ+) : ℕ)
      (finitePlaceDecompositionH1ToAdic F ((2 : ℕ+) : ℕ) v (h1OfCharacter ξ))
  have nonzero (ξ : finitePlaceAbsoluteDecompositionGroup F v →ₜ* Multiplicative (ZMod ((2 : ℕ+) : ℕ)))
      (hξ : ¬ ∀ σ : finitePlaceAbsoluteInertiaSubgroup F v, ξ σ.1 = 1) :
      eval ξ u ≠ 1 := by
    intro he
    have hr := (finitePlaceLocalReciprocityUnitCharacter_integralUnits_iff_unramified
      F (2 : ℕ+) v (finitePlaceDecompositionH1ToAdic F ((2 : ℕ+) : ℕ) v (h1OfCharacter ξ))).mp
        (hu (eval ξ).toMonoidHom he)
    rw [finitePlaceDecompositionH1ToAdic_mem_unramified_iff,
      mem_finitePlaceUnramifiedH1_iff] at hr
    exact hξ (fun σ => Multiplicative.toAdd.injective (hr σ))
  have he : eval χ u = eval ψ u :=
    (by decide +kernel : ∀ x y : Multiplicative (ZMod ((2 : ℕ+) : ℕ)), x ≠ 1 → y ≠ 1 → x = y)
      _ _ (nonzero _ hχ) (nonzero _ hψ)
  have hr : finitePlaceDecompositionH1ToAdic F ((2 : ℕ+) : ℕ) v
      (h1OfCharacter χ - h1OfCharacter ψ) ∈ localStandardUnramifiedH1 (v.adicCompletion F)
        (2 : ℕ+) := by
    apply (finitePlaceLocalReciprocityUnitCharacter_integralUnits_iff_unramified
      F (2 : ℕ+) v _).mp
    rw [map_sub]
    apply hu (localReciprocityUnitCharacter (v.adicCompletion F) ((2 : ℕ+) : ℕ) _).toMonoidHom
    exact localReciprocityUnitCharacter_sub_eq_one F 2 v _ _ _ he
  rw [finitePlaceDecompositionH1ToAdic_mem_unramified_iff,
    mem_finitePlaceUnramifiedH1_iff] at hr
  exact fun σ => Multiplicative.toAdd.injective (sub_eq_zero.mp (hr σ))

end UnitDistance.MixedTower.Relations
