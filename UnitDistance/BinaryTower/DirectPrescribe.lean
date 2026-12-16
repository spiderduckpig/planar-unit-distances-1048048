module

public import UnitDistance.BinaryTower.DirectOddGenerator
public import UnitDistance.MixedTower.Relations.Inertia
public import UnitDistance.MixedTower.Relations.Stage

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

/-! Prescribe any finite family of quadratic inertia restrictions away
from S. The product argument follows MixedTower.Relations.Prescribe. -/

noncomputable section
open WithZero NumberField IsDedekindDomain
open scoped NumberField
open UnitDistance.MixedTower.Relations

namespace UnitDistance.BinaryTower.DirectRelations

open ClassFieldTower.Martinet.Shafarevich ClassFieldTower.Cohomology
open UnitDistance.Sqrt241.Relation

variable (B : Type) [Field B] [NumberField B] (S : Set (HeightOneSpectrum (𝓞 B)))
    (outside : ∀ {v : HeightOneSpectrum (𝓞 B)}, v ∉ S → (2 : 𝓞 B) ∉ v.asIdeal)

include outside

private theorem one_character (hp : Odd (classNumber B)) (v : HeightOneSpectrum (𝓞 B))
    (χ : finitePlaceAbsoluteDecompositionGroup B v →ₜ* Multiplicative (ZMod 2)) :
    ∃ γ : Field.absoluteGaloisGroup B →ₜ* Multiplicative (ZMod 2),
      (v ∉ S → ∀ σ : finitePlaceAbsoluteInertiaSubgroup B v,
          χ σ.1 = γ (finitePlaceAbsoluteDecompositionInclusion B v σ.1)) ∧
      (∀ w : HeightOneSpectrum (𝓞 B), w ∉ S → w ≠ v →
        ∀ σ : finitePlaceAbsoluteInertiaSubgroup B w,
          γ (finitePlaceAbsoluteDecompositionInclusion B w σ.1) = 1) := by
  by_cases hv : v ∈ S
  · exact ⟨1,fun h => (h hv).elim,fun _ _ _ _ => rfl⟩
  by_cases hx : ∀ σ : finitePlaceAbsoluteInertiaSubgroup B v, χ σ.1 = 1
  · exact ⟨1,fun _ => hx,fun _ _ _ _ => rfl⟩
  obtain ⟨a,ha,hw⟩ := odd_generator B hp v
  have hn : ¬ IsSquare (a : B) := fun h => ha (h.map (v.valuation B))
  let γ := sqrtCharacter (a : B) hn
  refine ⟨γ,fun _ => ?_,?_⟩
  · exact ramified_eq B v (outside hv) χ
      (γ.comp (finitePlaceAbsoluteDecompositionInclusion B v)) hx
      (ramified_of_odd B _ hn v ha)
  · intro w h hs σ
    apply sqrtCharacter_inertia a hn w _ σ
    exact fun hm => (w.isPrime.mem_or_mem hm).elim (outside h) (hw w hs)

theorem prescribed (hp : Odd (classNumber B)) : PrescribedQuadraticInertia B (S) := by
  classical
  intro T χ
  choose γ h1 h2 using fun v : ↥T => one_character B S outside hp v.1 (χ v)
  let f : Field.absoluteGaloisGroup B →ₜ* Multiplicative (ZMod 2) :=
    { toFun := fun x => ∏ v, γ v x
      map_one' := by simp
      map_mul' := by intro x y; simp [Finset.prod_mul_distrib]
      continuous_toFun := continuous_finsetProd _ (fun v _ => (γ v).continuous_toFun) }
  refine ⟨f,?_,?_⟩
  · intro v hv σ
    change _ = ∏ w, γ w _
    rw [Finset.prod_eq_single_of_mem v (Finset.mem_univ _)]
    · exact h1 v hv σ
    · intro w _ hne
      exact h2 w _ hv (fun he => hne (Subtype.ext he.symm)) σ
  · intro v hv hvS σ
    change (∏ w, γ w _) = 1
    exact Finset.prod_eq_one (fun w _ => h2 w v hvS (fun he => hv (he.symm ▸ w.2)) σ)

end UnitDistance.BinaryTower.DirectRelations
