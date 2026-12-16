module

public import UnitDistance.BinaryTower.TransportConcrete

@[expose] public section

/-! Pass from a local marked comparison and the clock to the
concrete arithmetic data, removing all references to the chosen
residue isomorphism and the Artin--Schreier translation function. -/
namespace UnitDistance.BinaryTower.Ramification.Compare.Transport
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section

open UnitDistance.MixedTower.Local
open LocalFieldTheory RamificationTheory RamificationTheory.LocalField
open RamificationTheory.HilbertRamification.Higher
open RamificationTheory.DiscreteValuationField
open scoped ValuativeRel
open Finset
open ValuationTheory.DiscreteValuationField


open NumberField IsLocalRing
open scoped NumberField
open DirectRelations DirectRelations.Eleven
open Slope Slope.Coordinates Slope.Coordinates.Place
open ProfileDirect.MarkStage (cap)
open UnitDistance.BinaryTower.Ramification.Local


theorem concrete_of_marks (j : Fin 2) (d r : ℕ) (hd : d+1 = 2*(4+j.val)) (hr : 0 < r)
    (k : Type) [Field k] [Fintype k]
    {M B U : Type} [Field M] [CharP M 2] [Algebra (ZMod 2) M]
    [Algebra (Laurent k) M] [FiniteDimensional (Laurent k) M] [IsGalois (Laurent k) M]
    [Field B] [CharP B 2] [Fintype B] [Field U] [Fintype U]
    (T : CompleteDVF.{0,0} M) (c : B →+* M) (b : U →+* M)
    {α : Gal(M/Laurent k) → B}
    {v : B ≃+* ResidueField (localCompleteDVF (Adic j)).valuationSubring}
    {p : LocalGal j →* H k T (integral_constants T c)}
    {n : H k T (integral_constants T c) → ℕ}
    {a Y : M} (ha : algebraMap (Laurent k) M (s k) * a = 1)
    (hP : IsPGroup 2 Gal(M/Laurent k)) (hα : ∀ g : Gal(M/Laurent k), g Y = Y+c (α g))
    (hn : Clock k T (integral_constants T c) b (2*(4+j.val)) (2^r) n)
    (h : Readout k T (integral_constants T c) b (SmallAdic j) (Adic j) (LocalClosure j)
      (adicUnit j) (adicDigit j) (2*(4+j.val)) α (cap j) v p) :
    Concrete j d r k a Y (H k T (integral_constants T c)) n ⟨p,h.continuous⟩ (digitMap j c v) := by
  have h₁ : 1 < (2:ℕ)^r := one_lt_pow₀ (by decide) hr.ne'
  have ht (g : Gal(M/Laurent k)) : g Y - Y = c (α g) := by rw [hα,add_sub_cancel_left]
  refine ⟨?_,hP.to_subgroup _,(hn.zero _).mpr (Subgroup.one_mem _),hn.add,hn.conj,?_,
    hn.onto 1 h₁,h.onto,h.bounded,h.conjugation,digitMap_param j c v,?_,?_⟩
  · intro σ
    apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one ha)
    have he := congrArg σ ha
    rw [map_mul,σ.commutes,map_one] at he
    exact he.trans ha.symm
  · rw [hd]
    exact hn.act
  · intro g hg i
    change _ = ∑ t : Fin (d+1), (digitMap j c v) (digit i)^(2^t.val) *
      ((p g).val Y - Y)^(2^t.val)
    rw [hd]
    simp only [ht]
    exact Readout.sign_trace j h hn hα g hg i
  refine ⟨B,inferInstance,inferInstance,c,by rw [hd]; exact degree_card j v,?_⟩
  intro z
  obtain ⟨g,hg,he⟩ := h.translations z
  exact ⟨p g,(hn.zero _).mpr (h.constants _ hg), (ht _).trans (congrArg c he)⟩


end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
