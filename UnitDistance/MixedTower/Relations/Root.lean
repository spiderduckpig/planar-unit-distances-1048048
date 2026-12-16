module

public import UnitDistance.MixedTower.Relations.Simultaneous
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.Topology.Instances.ZMod

@[expose] public section
set_option maxHeartbeats 1300000

/-!
# Binary characters on local generating sets
-/

noncomputable section
namespace UnitDistance.MixedTower.Relations
set_option backward.isDefEq.respectTransparency false

theorem Generates.ext {A I : Type} [Group A] [TopologicalSpace A] {x : I → A}
    (h : Generates x) {P : Type} [Group P] [Finite P] [TopologicalSpace P]
    [DiscreteTopology P] (hp : IsPGroup 2 P) (f g : A →ₜ* P)
    (he : ∀ i, f (x i) = g (x i)) : f = g := by
  have hh : f.toMonoidHom.comp (FreeGroup.lift x) =
      g.toMonoidHom.comp (FreeGroup.lift x) := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,FreeGroup.lift_apply_of]
    exact he i
  ext a
  obtain ⟨w,hw⟩ := h.words (f.prod g) (prod_two hp hp) a
  exact (congrArg Prod.fst hw).symm.trans
    ((DFunLike.congr_fun hh w).trans (congrArg Prod.snd hw))

variable {K Ω : Type} [Field K] [Field Ω] [CharZero Ω] [Algebra K Ω]
  [IsGalois K Ω] {u : K} {r : Ω}

theorem root_char (hr : r^2 = algebraMap K Ω u) (hr0 : r ≠ 0) :
    ∃ η : Gal(Ω/K) →ₜ* Multiplicative (ZMod 2), ∀ g, (η g).toAdd = 0 ↔ g r = r := by
  classical
  have hs (g : Gal(Ω/K)) : g r = r ∨ g r = -r := by
    rw [← sq_eq_sq_iff_eq_or_eq_neg,← map_pow,hr,g.commutes]
  have hn : -r ≠ r := by rw [ne_eq,neg_eq_self]; exact hr0
  let f : Gal(Ω/K) →* Multiplicative (ZMod 2) :=
    { toFun := fun g => Multiplicative.ofAdd (if g r = r then 0 else 1)
      map_one' := by simp
      map_mul' := by
        intro g h
        apply Multiplicative.toAdd.injective
        rcases hs g with h1|h1 <;> rcases hs h with h2|h2 <;>
          simp [AlgEquiv.mul_apply,h2,h1,hn]
        decide +kernel }
  have he (g : Gal(Ω/K)) : (f g).toAdd = 0 ↔ g r = r := by
    simp [f]
  refine ⟨⟨f,?_⟩,he⟩
  refine continuous_of_continuousAt_one f ?_
  rw [ContinuousAt,map_one,Filter.Tendsto]
  intro s hs
  rw [Filter.mem_map]
  have h1 : (1 : Multiplicative (ZMod 2)) ∈ s := mem_of_mem_nhds hs
  have hopen := stabilizer_isOpen_of_isIntegral (K := K) r
  apply Filter.mem_of_superset (hopen.mem_nhds (MulAction.stabilizer Gal(Ω/K) r).one_mem)
  intro g hg
  change f g ∈ s
  rw [show f g = 1 from Multiplicative.toAdd.injective ((he g).mpr hg)]
  exact h1

end UnitDistance.MixedTower.Relations
