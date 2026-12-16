module

public import UnitDistance.MixedTower.Layers.Localization
public import UnitDistance.Upstream.Yamaguchi.ValuedFieldTheory.Ramification.HilbertRamification.DecompositionFieldLocalization

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
open NumberField IsDedekindDomain UnitDistance.NumberFieldAnalysis
open scoped Classical
namespace UnitDistance.MixedTower.Layers

variable {B K : Type} [Field B] [NumberField B] [Field K] [NumberField K] [Algebra B K]

section Abstract
variable {F E L Ω : Type} [Field F] [Field E] [Field L] [Field Ω]
    [Algebra F E] [Algebra L Ω]

/-- Normality removes any need to match the two embeddings pointwise. -/
theorem normal_range {k M N : Type} [Field k] [Field M] [Field N]
    [Algebra k M] [Normal k M] (i j : M →+* N)
    (h : ∀ x, i (algebraMap k M x) = j (algebraMap k M x)) :
    Set.range i = Set.range j := by
  let : Algebra k N := (i.comp (algebraMap k M)).toAlgebra
  let f : M →ₐ[k] N := ⟨i,fun _ => rfl⟩
  let g : M →ₐ[k] N := ⟨j,fun x => (h x).symm⟩
  have : Normal k f.fieldRange := Normal.of_algEquiv f.equivFieldRange
  have ht := (g.comp f.equivFieldRange.symm.toAlgHom).fieldRange_of_normal
  rw [← AlgHom.map_fieldRange,AlgEquiv.fieldRange_eq_top,← AlgHom.fieldRange_eq_map] at ht
  exact congrArg (fun a : IntermediateField k N => (a : Set N)) ht.symm

theorem adjoin_equiv [FiniteDimensional F E] [IsAlgClosed Ω]
    (s : F ≃+* L) {T : Type} [Field T] (z : T →+* E) (ι : T →+* Ω)
    (hz : IntermediateField.adjoin F (Set.range z) = ⊤)
    (hι : ∀ g : E →+* Ω, (∀ x, g (algebraMap F E x) = algebraMap L Ω (s x)) →
      Set.range (g.comp z) = Set.range ι) :
    ∃ u : E ≃+* IntermediateField.adjoin L (Set.range ι),
      ∀ x, u (algebraMap F E x) =
        algebraMap L (IntermediateField.adjoin L (Set.range ι)) (s x) := by
  let : Algebra F Ω := ((algebraMap L Ω).comp s.toRingHom).toAlgebra
  let j : E →ₐ[F] Ω := IsAlgClosed.lift
  let g := j.toRingHom
  let A := IntermediateField.adjoin L (Set.range ι)
  have hg (x) : g (algebraMap F E x) = algebraMap L Ω (s x) := j.commutes x
  have hr := hι g hg
  have hA : ∀ y, g y ∈ A := by
    intro y
    have hy : y ∈ IntermediateField.adjoin F (Set.range z) := by rw [hz]; trivial
    induction hy using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨t,rfl⟩ := hx
      exact IntermediateField.subset_adjoin L _ (hr ▸ (show g (z t) ∈ Set.range (g.comp z)
        from ⟨t,rfl⟩))
    | algebraMap x => rw [hg]; exact A.algebraMap_mem _
    | add x y _ _ hx hy => rw [map_add]; exact A.add_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact A.inv_mem hx
    | mul x y _ _ hx hy => rw [map_mul]; exact A.mul_mem hx hy
  have hB : ∀ y ∈ A, y ∈ Set.range g := by
    intro y hy
    induction hy using IntermediateField.adjoin_induction with
    | mem x hx =>
      rw [← hr] at hx
      obtain ⟨t,rfl⟩ := hx
      exact ⟨z t,rfl⟩
    | algebraMap x =>
      obtain ⟨x,rfl⟩ := s.surjective x
      exact ⟨_,hg x⟩
    | add x y _ _ hx hy =>
      obtain ⟨x,rfl⟩ := hx
      obtain ⟨y,rfl⟩ := hy
      exact ⟨_,map_add g x y⟩
    | inv x _ hx =>
      obtain ⟨x,rfl⟩ := hx
      exact ⟨_,map_inv₀ g x⟩
    | mul x y _ _ hx hy =>
      obtain ⟨x,rfl⟩ := hx
      obtain ⟨y,rfl⟩ := hy
      exact ⟨_,map_mul g x y⟩
  let u : E →+* A := g.codRestrict A.toSubring hA
  have hu : Function.Surjective u := by
    intro y
    obtain ⟨x,hx⟩ := hB _ y.property
    exact ⟨x,Subtype.ext hx⟩
  exact ⟨RingEquiv.ofBijective u ⟨u.injective,hu⟩,fun x => Subtype.ext (hg x)⟩

end Abstract
end UnitDistance.MixedTower.Layers
