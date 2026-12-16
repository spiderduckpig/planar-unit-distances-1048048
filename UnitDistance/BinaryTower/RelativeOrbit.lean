module

public import UnitDistance.BinaryTower.TwistedKernel
public import UnitDistance.BinaryTower.LocalDifferent

@[expose] public section

/-! Physical conjugation at a reciprocal generator normalizes the
relative group. Its orbit gives a separated family of the same size. -/
namespace UnitDistance.BinaryTower.ProfileSix
open NumberField NumberField.ComplexEmbedding Involutions
open scoped Classical
set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2500000
noncomputable section

variable {B K : Type} [Field B] [NumberField B] [Field K] [NumberField K] [Algebra B K]
    {φ : K →+* ℂ} {c : Gal(K/ℚ)}

def forget (B K : Type) [Field B] [NumberField B] [Field K] [NumberField K] [Algebra B K] :
    Gal(K/B) →* Gal(K/ℚ) := AlgEquiv.restrictScalarsHom ℚ

theorem forget_inj : Function.Injective (forget B K) :=
  AlgEquiv.restrictScalarsHom_injective ℚ

theorem conj_square (hc : IsConj φ c) : c*c=1 := by
  ext x
  apply φ.injective
  change φ (c (c x)) = φ x
  rw [hc.eq,hc.eq,star_star]

theorem normalizes (M : BaseData B)
    (hg : Algebra.adjoin ℚ ({(M.y:B)} : Set B) = ⊤)
    (hc : IsConj φ c) (hy : Reciprocal M c) (g : Gal(K/B)) :
    ∃ h, forget B K h = c * forget B K g * c := by
  let a := algebraMap B K (M.y:B)
  have he : c a = a⁻¹ := eq_inv_of_mul_eq_one_left hy
  let v := c * forget B K g * c
  have hv : v a = a := by
    change c (g (c a)) = a
    have ha : g a = a := g.commutes _
    rw [he,map_inv₀,ha,← he]
    exact DFunLike.congr_fun (conj_square hc) a
  let ι := IsScalarTower.toAlgHom ℚ B K
  have hl : v.toAlgHom.comp ι = ι :=
    AlgHom.ext_of_adjoin_eq_top hg (by
      intro y hy
      obtain rfl : y=(M.y:B) := Set.mem_singleton_iff.mp hy
      exact hv)
  exact ⟨{v.toRingEquiv with commutes' := fun b => DFunLike.congr_fun hl b},rfl⟩

theorem separated_orbit (B : Type) [Field B] [NumberField B] [Algebra B K] (c : Gal(K/ℚ)) :
    ∃ U : Finset Gal(K/B), U.card = (orbit (forget B K) c).card ∧ Separated c U := by
  let f := forget B K
  obtain ⟨U,_,hi,he⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
    (f:=twist f c) Set.univ (orbit f c) (by
      intro v hv
      obtain ⟨g,rfl⟩ := (twisted f c).mp hv
      exact ⟨g,Set.mem_univ _,rfl⟩)
  refine ⟨U,?_,?_⟩
  · change U.card = (orbit f c).card
    rw [← he,Finset.card_image_iff.mpr hi]
  intro u hu v hv hc
  have h : f (u*v⁻¹)*c = c*f (u*v⁻¹) := by ext x; exact hc x
  rw [map_mul,map_inv] at h
  have hh := congrArg (fun y => (f u)⁻¹*y*f v) h
  apply hi hu hv
  simpa [twist,mul_assoc] using hh.symm

end
end UnitDistance.BinaryTower.ProfileSix
