module

public import UnitDistance.ProTwoCompletedConsequence

@[expose] public section

/-!
# Pulling a representation back along a compact cover of its image
-/

noncomputable section
namespace UnitDistance.MixedTower.Relations

variable {A W T Q : Type} [Group A] [Group W] [Group T] [Group Q]
  [TopologicalSpace A] [TopologicalSpace W] [TopologicalSpace T] [TopologicalSpace Q]
  [CompactSpace W] [T2Space T]

theorem pullback (f : W →ₜ* T) (g : A →ₜ* T) (π : W →ₜ* Q)
    (hs : ∀ a, ∃ w, f w = g a) (hk : ∀ w, f w = 1 → π w = 1) :
    ∃ τ : A →ₜ* Q, ∀ a w, f w = g a → τ a = π w := by
  let r := ProCGroups.ContinuousMonoidHom.rangeRestrict f
  have hr : Function.Surjective r := by
    intro b
    obtain ⟨w,hw⟩ := b.2
    exact ⟨w,Subtype.ext hw⟩
  let p : A →ₜ* f.range :=
    { toFun := fun a => ⟨g a,hs a⟩
      map_one' := Subtype.ext (map_one g)
      map_mul' := fun a b => Subtype.ext (map_mul g a b)
      continuous_toFun := g.continuous.subtype_mk _ }
  have hker : r.toMonoidHom.ker ≤ π.toMonoidHom.ker := by
    intro w hw
    exact hk w (congrArg Subtype.val (show r w = 1 from hw))
  let q := r.toMonoidHom.liftOfSurjective hr ⟨π.toMonoidHom,hker⟩
  have he (w : W) : q (r w) = π w :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  have hq : Continuous q := by
    rw [(r.continuous.isClosedMap.isQuotientMap r.continuous hr).continuous_iff]
    exact (show q ∘ r = ⇑π from funext he).symm ▸ π.continuous
  let τ : A →ₜ* Q := (⟨q,hq⟩ : f.range →ₜ* Q).comp p
  refine ⟨τ,fun a w hw => ?_⟩
  change q (p a) = π w
  rw [show p a = r w from Subtype.ext hw.symm, he]

end UnitDistance.MixedTower.Relations
