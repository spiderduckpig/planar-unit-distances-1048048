module

public import UnitDistance.MixedTower.Base.Discriminant
public import UnitDistance.MixedTower.Base.ClassGroup
public import UnitDistance.MixedTower.Relations.Stage
public import UnitDistance.MixedTower.Relations.Character
public import UnitDistance.MixedTower.Relations.Inertia

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 2000000

/-!
# Prescribed inertia away from S and the global relation count
-/

noncomputable section
open NumberField IsDedekindDomain
open scoped NumberField
open ClassFieldTower.Martinet.Shafarevich ClassFieldTower.Cohomology
open UnitDistance.Sqrt241.Relation

namespace UnitDistance.MixedTower.Relations

variable (B : Type) [Field B] [NumberField B]

private theorem one_character (hp : Principal B) (v : HeightOneSpectrum (𝓞 B))
    (χ : finitePlaceAbsoluteDecompositionGroup B v →ₜ* Multiplicative (ZMod 2)) :
    ∃ γ : Field.absoluteGaloisGroup B →ₜ* Multiplicative (ZMod 2),
      (v ∉ Base.S B → ∀ σ : finitePlaceAbsoluteInertiaSubgroup B v,
          χ σ.1 = γ (finitePlaceAbsoluteDecompositionInclusion B v σ.1)) ∧
      (∀ w : HeightOneSpectrum (𝓞 B), w ∉ Base.S B → w ≠ v →
        ∀ σ : finitePlaceAbsoluteInertiaSubgroup B w,
          γ (finitePlaceAbsoluteDecompositionInclusion B w σ.1) = 1) := by
  by_cases hv : v ∈ Base.S B
  · exact ⟨1,fun h => (h hv).elim,fun _ _ _ _ => rfl⟩
  by_cases hx : ∀ σ : finitePlaceAbsoluteInertiaSubgroup B v, χ σ.1 = 1
  · exact ⟨1,fun _ => hx,fun _ _ _ _ => rfl⟩
  obtain ⟨a,ha,hw⟩ := uniformizer B v hv hp
  have hn := pi_nonsquare _ ha
  let γ := sqrtCharacter (a : B) hn
  refine ⟨γ,fun _ => ?_,?_⟩
  · exact ramified_eq B v (outside_two B hv) χ
      (γ.comp (finitePlaceAbsoluteDecompositionInclusion B v)) hx
      (ramified B _ hn v ha)
  · intro w h hs σ
    apply sqrtCharacter_inertia a hn w _ σ
    exact fun hm => (w.isPrime.mem_or_mem hm).elim (outside_two B h) (hw w h hs)

theorem prescribed (hp : Principal B) : PrescribedQuadraticInertia B (Base.S B) := by
  classical
  intro T χ
  choose γ h1 h2 using fun v : ↥T => one_character B hp v.1 (χ v)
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

theorem rank (D : Base.Data B) :
    FiniteDimensional (ZMod 2)
        (continuousCohomologyZModPLifted 2 (Global B (Base.S B)) 2) ∧
      Module.finrank (ZMod 2)
        (continuousCohomologyZModPLifted 2 (Global B (Base.S B)) 2) ≤ 6 := by
  have := D.totallyComplex
  exact h2 B (Base.S B) (Base.SFin B) (fun v => Base.mem_SFin_iff v)
    D.SFin_card D.exists_five (prescribed B D.principalize)

end UnitDistance.MixedTower.Relations
