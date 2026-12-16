module

public import UnitDistance.BinaryTower.TransportConvert

@[expose] public section

/-! Construct the arithmetic input using one Artin--Schreier
coordinate over any admissible finite alphabet. The ground ring
and its pole map are those of the given period, and the smaller
base has residue degree four or five. -/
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


attribute [local instance] Slope.Coordinates.Place.inclusion

variable {R : Type} [Ring R] [CharP R 2] [Finite R]
    {W : ℕ → AddSubgroup R} {x : ℕ → R} {L : ℕ} {Z : Cut}

theorem concrete (j : Fin 2) (d : ℕ) (hd : d+1 = 2*(4+j.val)) (r : ℕ) (hr : 0 < r)
    (g : Weights W x) (hl : W (L+1) = ⊥) (h₀ : W 0 = ⊤) (ha : Anchors Z x L)
    (hx : ∀ i, x (i+(d+1)*2^r) = x i) (hz : (Z.a:ℝ)/Z.b ≤ cap j)
    (y : ∀ (k : Type) [Field k] [Fintype k] [CharP k 2], ground k x ((d+1)*2^r))
    (hy : ∀ (k : Type) [Field k] [Fintype k] [CharP k 2],
      (y k)^(2^(d+1)) + y k = pole k x ((d+1)*2^r)) :
    ∃ k : Type, ∃ (_ : Field k) (_ : Fintype k) (_ : CharP k 2),
      ∃ M : Type, ∃ (_ : Field M) (_ : CharP M 2) (_ : Algebra (ZMod 2) M)
        (_ : Algebra (Laurent k) M)
        (v : ground k x ((d+1)*2^r) →+* M) (H : Subgroup Gal(M/Laurent k))
        (_ : H.Normal) (_ : Finite H) (_ : TopologicalSpace H) (_ : IsTopologicalGroup H)
        (_ : DiscreteTopology H) (n : H → ℕ) (p : LocalGal j →ₜ* H)
        (f : 𝓞 Direct.B →+* M),
        Concrete j d r k (v (pole k x ((d+1)*2^r))) (v (y k)) H n p f := by
  obtain ⟨k,B,U,hk₁,hk₂,hk₃,hB₁,hB₂,hB₃,hU₁,hU₂,hU₃,hkU,hk,hB,hU,⟨e⟩⟩ :=
    finite_clocks (4+j.val) r (by omega)
  have hN : (4+j.val)*2^(r+1) = (d+1)*2^r := by rw [hd,pow_succ]; ring
  have hb := bounded_field k U (by omega : 0 < 4+j.val) (r+1) hk
    (by rw [hN,hd,hU]) h₀ hl g ha (by rw [hN]; exact hx)
  dsimp only at hb
  rw [hN] at hb
  obtain ⟨M,hfin,hgal,hP,hlim,⟨i⟩,_,v,hv⟩ := hb
  let b := i.toRingHom.comp (const U)
  let c := b.comp e
  let : CharP M 2 := charP_of_injective_ringHom c.injective 2
  let : Algebra (ZMod 2) M := ZMod.algebra _ _
  have hB' : Fintype.card B = (Fintype.card k)^2 := by
    rw [hk,hB,← pow_mul,Nat.mul_comm 2]
  have hY : (v (y k))^(Fintype.card B) + v (y k) = v (pole k x ((d+1)*2^r)) := by
    rw [hB,← hd,← map_pow,← map_add,hy]
  have hU' : Fintype.card U = (Fintype.card B)^(2^r) := by rw [hB,← pow_mul,hU]
  obtain ⟨T,α,w,p,hH,hα,h⟩ := absolute k (SmallAdic j) (Adic j) (LocalClosure j)
    (by omega : 2 ≤ 4+j.val) hk hB' (small_degree j) (hz.trans_lt (cap_small j)) hlim
    ((small_card j).trans hk.symm) ((dyad_card j).trans hB.symm) (small_two j)
    c hv hY i (one_lt_pow₀ (by decide) hr.ne') hU' hP
    (adicUnit_unit j) (adicUnit_pow j)
  have h' : Readout k T (integral_constants T c) b (SmallAdic j) (Adic j) (LocalClosure j)
      (adicUnit j) (adicDigit j) (2*(4+j.val)) α (cap j) w p := by
    refine ⟨h.onto,h.continuous,?_,h.conjugation,h.constants,h.translations,h.signs⟩
    obtain ⟨E,hf,hg,hk',he⟩ := h.bounded
    exact ⟨E,hf,hg,hk',fun t ht => he t (hz.trans_lt ht)⟩
  obtain ⟨n,hn⟩ := clock_exists k T (integral_constants T c) b hB hU hB' hH
  let H' := H k T (integral_constants T c)
  exact ⟨k,hk₁,hk₂,hk₃,M,inferInstance,inferInstance,inferInstance,inferInstance,
    v,H',inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    n,⟨p,h.continuous⟩,digitMap j c w,
    concrete_of_marks j d r hd hr k T c b hv hP hα hn h'⟩


end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
